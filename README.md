# GhostCell: A Thread-Safe Zero-Cost Abstraction for Shared Mutable State in Rust

This is the artifact accompanying our paper.
It consists of two parts: a Rust implementation with examples and benchmarks, and a Coq proof.

# Rust implementation

To build and run the Rust code, you will need to
[install cargo](https://doc.rust-lang.org/stable/cargo/getting-started/installation.html).

## Examples

The Rust examples in the paper can be found in `ghostcell-examples/examples/`.
More specifically:
- For Section 2, see `branded_vec.rs`
- For Section 3, see `linked_list_arc_rwlock.rs`
- For Section 4, see `linked_list_arc_ghostcell.rs`

To run an example, use `cargo run --example branded_vec` from the `ghostcell-examples` directory.

## Benchmarks

The source code for `GhostCell` and for the benchmarks that we ran can be found in `ghostcell-examples`.
The `GhostCell` code is in `ghostcell-examples/src/lib.rs`, the benchmarks are in `ghostcell-examples/benches/linked_list.rs`.

The benchmark results are in `criterion-data`; open `report/index.html` in a browser to view them.
You can run the benchmarks again from the `ghostcell-examples` directory with the command `cargo bench`.
You can filter benchmarks to run by keywords, for example `cargo bench "ghostcell"` will run all GhostCell benchmarks.

# Coq proof

Our Coq proof is based on the RustBelt formalization at https://gitlab.mpi-sws.org/iris/lambda-rust (in particular, the `opam` file is unchanged from there).

## Prerequisites

This version is known to compile with:

 - Coq 8.11.0
 - A development version of [Iris](https://gitlab.mpi-sws.org/iris/iris)

## Building from source

When building from source, we recommend to use opam (2.0.0 or newer) for
installing the dependencies.  This requires the following two repositories:

    opam repo add coq-released https://coq.inria.fr/opam/released
    opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git

Once you got opam set up, run `make build-dep` to install the right versions
of the dependencies.

Run `make -jN` to build the full development, where `N` is the number of your
CPU cores.

To update, do `git pull`.  After an update, the development may fail to compile
because of outdated dependencies.  To fix that, please run `opam update`
followed by `make build-dep`.

## Where to find the proofs

The `BrandedVec` soundness proof is in `theories/typing/lib/brandedvec.v`.
The `GhostCell` soundness proof is in `theories/typing/lib/ghostcell.v`.
