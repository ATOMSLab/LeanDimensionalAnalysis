import PhysicalVariables.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

universe u v
variable {B : Type u} {V : Type v} [Field V]

#eval Lean.versionString

open PhysicalVariable

structure LJparams (B V) [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] where
  (σ ε : PhysicalVariable B V)
  (dimσ : σ.dim = dimension.length B V)
  (dimε : ε.dim = dimension.energy B V)
structure molecule (B V) [Field V] [HasBaseLength B] [HasBaseMass B] where
(mass positionX positionY positionZ: PhysicalVariable B V)
(hmass : mass.dim = dimension.mass B V)
(hX : positionX.dim = dimension.length B V)
(hY : positionY.dim = dimension.length B V)
(hZ : positionZ.dim = dimension.length B V)


-- Actual definition of the Lennard Jones potential with constrains on the dimensions
noncomputable def LennardJonesPotentialEnergy {B V} [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B]
 (p : LJparams B V) (r: PhysicalVariable B V):
  PhysicalVariable B V := 4 • (p.ε * ((p.σ/r)^(12) - (p.σ/r)^6))

theorem LJ_zero_energy {B V} [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] (p : LJparams B V) (hσ : p.σ.value ≠ 0) :
  LennardJonesPotentialEnergy p p.σ = ⟨0,dimension.energy B V⟩ := by
  unfold LennardJonesPotentialEnergy
  change (4 • (p.ε * ((p.σ / p.σ)^12 - (p.σ / p.σ)^6))) = { value := 0, dim := dimension.energy B V }
  rw [PhysicalVariable.div_self_cancel hσ, PhysicalVariable.one_pow, PhysicalVariable.one_pow,
      ← dimension.one_eq_dimensionless, one_pow, one_pow,PhysicalVariable.sub_def]
  simp
  rw [p.dimε, dimension.energy]
  simp

theorem LJ_eq {B V} [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] (p : LJparams B V) {r : PhysicalVariable B V} (hr : r.dim = dimension.length B V):
  LennardJonesPotentialEnergy p r = ⟨4*(p.ε.value*((p.σ.value/r.value)^12-(p.σ.value/r.value)^6)),dimension.energy B V⟩ := by
  unfold LennardJonesPotentialEnergy
  simp
  simp [p.dimε,p.dimσ,hr]

theorem LJ_eq_val {B V} [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] (p : LJparams B V):
  PhysicalVariable.to_val_fun (fun (r : PhysicalVariable B V) => LennardJonesPotentialEnergy p r) = fun r => (4*(p.ε.value*((p.σ.value/r)^12-(p.σ.value/r)^6))) := by
  unfold LennardJonesPotentialEnergy
  unfold PhysicalVariable.to_val_fun
  funext b
  simp


theorem LJ_deriv {B V} [NontriviallyNormedField V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B]  (p : LJparams B V)
(r : PhysicalVariable B V) (hr0 : r.value ≠ 0) (hr : r.dim = dimension.length B V) : PhysicalVariable.deriv (LennardJonesPotentialEnergy p) r =  4• (p.ε * (-12•p.σ^12/r^13 + 6•p.σ^6/r^7)) := by
  rw [PhysicalVariable.deriv]
  simp
  constructor
  simp [LJ_eq_val]
  have h : (fun x ↦ (p.σ.value / x) ^ 12) = fun x ↦ (p.σ.value)^12 / (x) ^ 12 := by
    · funext x; rw [div_pow]
  have h2 : (fun x ↦ (p.σ.value / x) ^ 6) = fun x ↦ (p.σ.value)^6 / (x) ^ 6 := by
    · funext x; rw [div_pow]
  left; left
  rw [deriv_fun_sub, h, h2, deriv_fun_div, deriv_fun_div, deriv_fun_pow]
  simp [deriv_const]
  field_simp
  · norm_num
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
  simp [dimension.derivative]
  unfold PhysicalVariable.to_dim_fun
  unfold LennardJonesPotentialEnergy
  simp [hr, p.dimσ, p.dimε]
  funext j
  ring_nf
  have h : (fun i ↦ 6 * dimension.length B V i - 7 * dimension.length B V i) = (fun i => -(dimension.length B V i)) := by
    · funext i; ring_nf
  simp
  ring_nf













-- things to add for chem community
-- if epsilon in kcal vs equiv kelvin, who makes sure its right? - show unit conversion
-- vectors/matrices?
-- [length,length,length]
-- [length,mass,force,...]
