module -- deprecated_module: ignore

public import Batteries.Data.Random.MersenneTwister

deprecated_module
  "This module has been moved to the half-cell `fgdorais/lean4-random` as \
  `Random.Engine.MersenneTwister`, in namespace `Random.MersenneTwister`; \
  the default seed of `mt19937` and `mt19937_64` is now `5489`, as in `std::mt19937`"
  (since := "2026-12-25")
