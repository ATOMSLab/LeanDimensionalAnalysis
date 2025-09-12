import DimensionalAnalysis.Dimensions
import Mathlib.Tactic

universe u v
variable {B : Type u} {E : Type v} [CommRing E] [HasBaseLength B] [HasBaseTime B]
open dimension
theorem accel_eq_vel_div_time : acceleration B E = velocity B E / time B E := by
  rw[acceleration,velocity,pow_two,div_div]
variable [HasBaseMass B]
theorem reynolds_eq_dimless : reynolds_number B E = dimensionless B E := by
  rw [reynolds_number,mass_density,volume,velocity,dynamic_viscocity, ← one_eq_dimensionless, div_eq_one]
  rw [mul_assoc,mul_comm (length B E/time B E),mul_div,pow_three,
  ← mul_div_assoc,mul_comm,← mul_div_assoc,mul_comm _ (length B E * length B E), mul_div_mul_comm,
  ← div_one (length B E * length B E),div_div_div_cancel_left,div_one,one_mul,div_div]

macro "evalAutoDim" : tactic =>
  `(tactic|
    (first | rfl
           | try rw [mul_one,one_mul,mul_comm,one_eq_dimensionless]
             try simp
             try funext
             try module
             try ring_nf
             try field_simp
             try simp
             try rfl

    ))
