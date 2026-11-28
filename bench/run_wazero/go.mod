module gosling_bench

go 1.25.0

require github.com/tetratelabs/wazero v1.0.0

require golang.org/x/sys v0.44.0 // indirect

replace github.com/tetratelabs/wazero => ../../vendor/wazero
