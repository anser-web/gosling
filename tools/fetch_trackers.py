#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lemon4ksan

"""
tools/fetch_trackers.py
Downloads complete bugtrackers (all issues and pull requests) for major WebAssembly
implementations and the official specification repository using `gh` CLI.
Saves them into .gemini/bugtrackers/<repo_slug>_{issues,prs}.json.
"""

import json
import subprocess
import sys
from pathlib import Path

REPOSITORIES = [
    "wasm3/wasm3",
    "bytecodealliance/wasm-micro-runtime",
    "tetratelabs/wazero",
    "WebAssembly/spec",
    "bytecodealliance/wasmtime",
]

FIELDS = "number,title,state,createdAt,closedAt,author,labels,url,body"


def run_gh_list(repo: str, item_type: str, out_file: Path):
    print(f"[*] Fetching all {item_type} for {repo}...")
    cmd = [
        "gh",
        item_type,
        "list",
        "--repo",
        repo,
        "--state",
        "all",
        "--limit",
        "30000",
        "--json",
        FIELDS,
    ]
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=True,
        )
        data = json.loads(proc.stdout)
        with open(out_file, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
        print(
            f"    [OK] Saved {len(data)} {item_type} to {out_file.name} ({out_file.stat().st_size / (1024 * 1024):.2f} MB)"
        )
    except subprocess.CalledProcessError as e:
        print(f"    [FAIL] gh {item_type} list failed for {repo}: {e.stderr}", file=sys.stderr)
    except json.JSONDecodeError as e:
        print(f"    [FAIL] Failed to parse JSON for {repo}: {e}", file=sys.stderr)


def main():
    root = Path(__file__).resolve().parent.parent
    target_dir = root / ".gemini" / "bugtrackers"
    target_dir.mkdir(parents=True, exist_ok=True)

    print(f"=== Downloading WebAssembly Bugtrackers to {target_dir} ===")
    for repo in REPOSITORIES:
        slug = repo.replace("/", "_")
        issues_path = target_dir / f"{slug}_issues.json"
        prs_path = target_dir / f"{slug}_prs.json"

        if not issues_path.exists():
            run_gh_list(repo, "issue", issues_path)
        else:
            print(f"[SKIP] {issues_path.name} already exists.")

        if not prs_path.exists():
            run_gh_list(repo, "pr", prs_path)
        else:
            print(f"[SKIP] {prs_path.name} already exists.")

    print("\n[+] All requested bugtrackers processed.")


if __name__ == "__main__":
    main()
