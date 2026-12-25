# Image for the offline replay. Network is needed only to build it and to fetch.
FROM rust:1.97.1-bookworm AS rust
RUN rustup component add rustc-dev llvm-tools

FROM python:3.12-bookworm
COPY --from=rust /usr/local/rustup /usr/local/rustup
COPY --from=rust /usr/local/cargo /usr/local/cargo
ENV RUSTUP_HOME=/usr/local/rustup CARGO_HOME=/usr/local/cargo \
    PATH=/usr/local/cargo/bin:/usr/local/bin:/usr/bin:/bin PYTHONDONTWRITEBYTECODE=1
