import Weight.FinalInputs
import Weight.FreeScalar

/-! # Discharging the scalar interface -/

namespace Weight.Final

/-- All seven contracts, with the same prices and denominators as the
finite sums. The two definitions of each scalar expression agree by reduction. -/
theorem inputs : Inputs := by
  intro z hz hz'
  exact {
    price_floor := @FreeScalar.price_floor z hz hz'
    exp_floor := @FreeScalar.exp_floor
    log_saving := @FreeScalar.log_saving z hz hz'
    price_secondary := @FreeScalar.price_secondary z hz hz'
    price_diffuse := @FreeScalar.price_diffuse z hz hz'
    diffuse := @FreeScalar.diffuse z hz hz'
    dominant := @FreeScalar.dominant z hz hz'
  }

end Weight.Final
