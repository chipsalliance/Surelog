# Surelog Install and Build Instructions

Executable: `surelog`

## Clone and Initialize Submodules

To build and use Surelog you do not need the regression tests (`tests/`
and `third_party/tests/`, most of the repository's size). Clone without
them:

```
git clone --filter=blob:none --sparse https://github.com/chipsalliance/Surelog.git
cd Surelog
make checkout
```

`--filter=blob:none` downloads file contents only for the files that are
checked out, and `make checkout` checks out everything except the
regression tests and initializes the submodules, also as partial clones.
The result is about 260 MB, against about 1.7 GB for a full clone with
its submodules. It needs git 2.35 or newer (2.36 for partial-clone
submodules; older git clones them in full).

### Developer checkout

To run the tests (`make test`, `make regression`, `scripts/regression.py`,
the install tests), check out the regression tests too:

```
make checkout-dev
```

This can be run in a clone made either way; with a partial clone the test
files are fetched on demand. `make checkout` switches back. A plain
`git clone` followed by `git submodule update --init --recursive` is also a
developer checkout. The CI uses developer checkouts.

## Build Dependencies

* cmake >= 3.13
* gcc >= 11
* python >= 3.6+
  * orderedmultidict
  * psutil (required to run regression tests)

### Ubuntu/Debian

`sudo apt-get install build-essential cmake git pkg-config tclsh swig uuid-dev libgoogle-perftools-dev python3 python3-orderedmultidict python3-psutil python3-dev default-jre lcov zlib1g-dev`

*Note:* If you intend to change the grammar, add: `sudo apt-get install ant`

*Note:* If you have a version of cmake before 3.13 on your system
(check with `cmake --version`), you need get a version that is more current.
On Debian-like systems (includes Ubuntu), that would be
```
wget -q -O- https://apt.kitware.com/keys/kitware-archive-latest.asc | sudo apt-key add -
sudo add-apt-repository 'deb https://apt.kitware.com/ubuntu/ xenial main'
sudo apt-get remove -y cmake
sudo apt-get install -y cmake
```


### Nix Package Manager

In a [nix environment](https://nixos.org) simply type `nix-shell` to set up the dependencies.


## Build Instructions

```
make
```

For debug builds:
```
make debug
```

For address sanitization build:
```
export CXX='clang++-12' (or above)
rm -rf build/
cmake -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_FLAGS="-fsanitize=address -fno-omit-frame-pointer" -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DSURELOG_WITH_TCMALLOC=Off -S . -B build
make -j
rm -rf dbuild/
cmake -DCMAKE_BUILD_TYPE=Debug -DCMAKE_CXX_FLAGS="-fsanitize=address -fno-omit-frame-pointer" -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DSURELOG_WITH_TCMALLOC=Off -S . -B dbuild
make -j



As a guide where unit tests are not covering code yet (we're using [gtest]),
run

```
make coverage-build/html
```

This creates an HTML output allowing to drill down to each line indicating
if it was covered in a unit test.

Helping out here would be in particular useful to the project, as most code
is only covered by regression tests currently but not by targeted unittests
explicitly probing the correctness of the implemented functionality.

Installation:
```
make install
```

The installation path may be set by specifying a `PREFIX`. The default is `/usr/local`.
For example:
```
make install PREFIX=~/.local
```


  * or see [`src/README`](./src/README.md)

[gtest]: https://github.com/google/googletest
