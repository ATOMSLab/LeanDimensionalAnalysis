import PhysicalVariables.Basic_GradedStructure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

universe u v
variable {B : Type u} {V : Type v} [Field V]

#eval Lean.versionString

open PhysicalVariable


-- Actual definition of the Lennard Jones potential with constrains on the dimensions
noncomputable def LennardJonesPotentialEnergy {B V} [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] (σ : PhysicalVariable (dimension.length B V))
(ε : PhysicalVariable (dimension.energy B V)) (r: PhysicalVariable (dimension.length B V)):
  PhysicalVariable (dimension.energy B V) := 4 • ↑(ε * (↑(σ/r).Pow (12) - (σ/r).Pow 6))

theorem LJ_zero_energy {B V} [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] (σ : PhysicalVariable (dimension.length B V))
(ε : PhysicalVariable (dimension.energy B V)) (hσ : σ.value ≠ 0) :
  LennardJonesPotentialEnergy σ ε σ  = ⟨0⟩ := by
  unfold LennardJonesPotentialEnergy
  simp
  right
  congr
  simp
  right
  rw [div_self hσ, one_pow, one_pow, sub_eq_zero]
  rfl


theorem LJ_eq_val {B V} [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] (σ : PhysicalVariable (dimension.length B V))
(ε : PhysicalVariable (dimension.energy B V)) :
  PhysicalVariable.to_val_fun (fun (r : PhysicalVariable (dimension.length B V)) => LennardJonesPotentialEnergy σ ε r) = fun r => (4*(ε.value*((σ.value/r)^12-(σ.value/r)^6))) := by
  unfold LennardJonesPotentialEnergy
  unfold PhysicalVariable.to_val_fun
  funext b
  simp
  left
  rfl


theorem LJ_deriv {B V} [NontriviallyNormedField V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] (σ : PhysicalVariable (dimension.length B V))
(ε : PhysicalVariable (dimension.energy B V)) {r : PhysicalVariable (dimension.length B V)} (hr0 : r.value ≠ 0) :
PhysicalVariable.deriv (LennardJonesPotentialEnergy σ ε) r =  4 • ↑(ε * (-12•↑(σ.Pow 12/r.Pow 13) + 6•σ.Pow 6/r.Pow 7)) := by
  rw [PhysicalVariable.deriv]
  simp [LJ_eq_val]
  left
  have h : (fun x ↦ (σ.value / x) ^ 12) = fun x ↦ (σ.value)^12 / (x) ^ 12 := by
    · funext x; rw [div_pow]
  have h2 : (fun x ↦ (σ.value / x) ^ 6) = fun x ↦ (σ.value)^6 / (x) ^ 6 := by
    · funext x; rw [div_pow]
  rw [deriv_fun_sub, h, h2, deriv_fun_div, deriv_fun_div, deriv_fun_pow]
  simp [deriv_const]
  congr
  ring_nf
  field_simp [hr0]
  rw [mul_comm (r.value^6) (_-_),← div_eq_iff (pow_ne_zero 6 hr0),mul_div_assoc,sub_div, mul_comm _ 6, mul_div_assoc, div_self (pow_ne_zero 6 hr0),
    mul_one,mul_sub,sub_right_inj, mul_assoc,mul_comm (r.value^7),← div_eq_iff (pow_ne_zero 7 hr0), show σ.value ^ 6 * (σ.value ^ 6 * 12 / r.value ^ 6) / r.value ^ 7 = 12*σ.value^12/r.value^13 by field_simp, mul_div_assoc]
  rfl
  simp
  simp
  simp
  simp [pow_ne_zero 6 hr0]
  simp
  simp
  simp [hr0]
  simp [h]
  aesop
  aesop













-- things to add for chem community
-- if epsilon in kcal vs equiv kelvin, who makes sure its right? - show unit conversion
-- vectors/matrices?
-- [length,length,length]
-- [length,mass,force,...]
