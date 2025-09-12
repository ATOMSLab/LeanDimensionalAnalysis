import DimensionalAnalysis.DimensionalHomogeneity
universe u v
-- Defining physical variables and PhysicalVariables

structure PhysicalVariable {B : Type u} {V : Type v} [Field V] (dim : dimension B V) where
(value : V)


namespace PhysicalVariable
protected def cast {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V} (Q : PhysicalVariable d1) (_ : d1=d2 := by evalAutoDim) :
PhysicalVariable d2 := ⟨Q.value⟩

prefix:100 (priority := high) "↑" => PhysicalVariable.cast

-- Multiplication
protected def Mul {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V}:
PhysicalVariable d1 →  PhysicalVariable d2 → PhysicalVariable (d1*d2)
| a,b => PhysicalVariable.mk (a.value*b.value)

instance {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V}: HMul (PhysicalVariable d1) (PhysicalVariable d2) (PhysicalVariable (d1*d2)) := ⟨PhysicalVariable.Mul⟩

protected def smul {B : Type u} {V : Type v} [Field V] {M} [SMul M V] {d : dimension B V}: M → PhysicalVariable d → PhysicalVariable d
| n,a => PhysicalVariable.mk (n•a.value)

instance {B : Type u} {V : Type v} [Field V] {M} [SMul M V] {d : dimension B V} : SMul M (PhysicalVariable d) := ⟨PhysicalVariable.smul⟩

-- Division
protected def Div {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V}:
PhysicalVariable d1 →  PhysicalVariable d2 → PhysicalVariable (d1/d2)
| a,b => PhysicalVariable.mk (a.value/b.value)

instance {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V} : HDiv (PhysicalVariable d1) (PhysicalVariable d2) (PhysicalVariable (d1/d2)) := ⟨PhysicalVariable.Div⟩

--Addition
protected def Add {B : Type u} {V : Type v} [Field V] {d : dimension B V} :
  PhysicalVariable d → PhysicalVariable d → PhysicalVariable d
| a, b => ⟨a.value + b.value⟩

instance {B : Type u} {V : Type v} [Field V] {d : dimension B V} : Add (PhysicalVariable d) := ⟨PhysicalVariable.Add⟩

-- Subtraction
protected def Sub {B : Type u} {V : Type v} [Field V] {d : dimension B V} :
  PhysicalVariable d → PhysicalVariable d → PhysicalVariable d
| a, b => ⟨a.value - b.value⟩


instance {B : Type u} {V : Type v} [Field V] {d : dimension B V} : Sub (PhysicalVariable d) := ⟨PhysicalVariable.Sub⟩

-- Powers
protected def Pow {B : Type u} {V1 : Type v} {V2} [Field V1] [HPow V1 V2 V1] [SMul V2 V1] {d : dimension B V1} (a : PhysicalVariable d) (n : V2):
(PhysicalVariable ((d^n) : dimension B V1) ) := ⟨a.value^n⟩

--Negation
instance {B : Type u} {V : Type v} [Field V] {d : dimension B V} : Neg (PhysicalVariable d) := ⟨fun a => ⟨(-1)*a.value⟩⟩

--Zero
instance {B : Type u} {V : Type v} [Field V] {d : dimension B V} : Zero (PhysicalVariable d) := ⟨⟨(0:V)⟩⟩

--One
instance {B : Type u} {V : Type v} [Field V] {d : dimension B V} : One (PhysicalVariable d) := ⟨⟨(1:V)⟩⟩

protected def to_val_fun {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V} (f : PhysicalVariable d1 → PhysicalVariable d2) : V → V
| a => (f ⟨a⟩).value


protected noncomputable def deriv {B : Type u} {V : Type v} [NontriviallyNormedField V] {d1 d2 : dimension B V} (f : PhysicalVariable d1 → PhysicalVariable d2)
(x : PhysicalVariable d1) : PhysicalVariable (d2/d1) :=
  let val' := deriv (PhysicalVariable.to_val_fun f) x.value
  ⟨val'⟩

@[simp] protected lemma add_def {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a b : PhysicalVariable d) : a+b = ⟨a.value+b.value⟩ := by rfl
@[simp] protected lemma sub_def {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a b : PhysicalVariable d) : a-b = ⟨a.value-b.value⟩ := by rfl
@[simp] protected lemma neg_def {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a: PhysicalVariable d) : -a = ⟨-1*a.value⟩ := by rfl
@[simp] protected lemma one_def {B : Type u} {V : Type v} [Field V] {d : dimension B V} : (1 : PhysicalVariable d) = ⟨(1:V)⟩ := by rfl
@[simp] protected lemma zero_def {B : Type u} {V : Type v} [Field V] {d : dimension B V} : (0 : PhysicalVariable d) = ⟨(0:V)⟩  := by rfl
@[simp] protected lemma mul_def {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V} (a : PhysicalVariable d1) (b : PhysicalVariable d2) : a*b =  ⟨a.value*b.value⟩ := by rfl
@[simp] protected lemma div_def {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V} (a : PhysicalVariable d1) (b : PhysicalVariable d2) : a/b =  ⟨a.value/b.value⟩:= by rfl
@[simp] protected lemma pow_def {B : Type u} {V : Type v} {V2} [Field V] [HPow V V2 V] [SMul V2 V] {d : dimension B V} (a : PhysicalVariable d) (n : V2) : a.Pow n =  ⟨a.value^n⟩ := by rfl
@[simp] protected lemma smul_def {B : Type u} {V : Type v} [Field V] {M} [SMul M V] {d : dimension B V} (a : PhysicalVariable d) (n : M) : n•a =  ⟨n•a.value⟩ := by rfl

/-
instance {B : Type u} {V : Type v} [Field V] : OfNat (PhysicalVariable B V) n where
  ofNat := {
    value := n,
    dim   := dimension.dimensionless B V
  }

instance {B V : Type} [Field V] [OfScientific V] : OfScientific (PhysicalVariable B V) where
  ofScientific := fun (m : Nat) (s : Bool) (e : Nat) =>
    {
      value := OfScientific.ofScientific m s e,
      dim   := dimension.dimensionless B V
    }

-/

protected theorem mul_comm {B : Type u} {V : Type v} [Field V] {d1 d2 : dimension B V}
(a : PhysicalVariable d1) (b : PhysicalVariable d2) : ↑(a*b) = (b*a) := by simp [PhysicalVariable.cast]; rw [mul_comm]

protected theorem add_assoc {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a b c : PhysicalVariable d) : a+b+c = a+(b+c) := by
  simp
  rw [add_assoc]

protected theorem add_comm {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a b: PhysicalVariable d) : a + b = b + a:= by
  simp
  rw [add_comm]

protected theorem sub_eq_add_neg {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a b: PhysicalVariable d) : a - b = a + -b:= by
  simp
  rw [sub_eq_add_neg]

protected theorem neg_add_cancel {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a : PhysicalVariable d) : -a+a = 0 := by
  rw [PhysicalVariable.add_comm, ← PhysicalVariable.sub_eq_add_neg]
  simp;

protected theorem zero_add {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a : PhysicalVariable d) : 0 + a = a := by
  simp

protected theorem add_zero {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a : PhysicalVariable d) : a + 0 = a := by
  simp

protected theorem nsmul_zero {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a : PhysicalVariable d) : 0•a = 0 := by
  simp

protected theorem nsmul_succ {B : Type u} {V : Type v} [Field V] {d : dimension B V} (n : ℕ) (a : PhysicalVariable d) : (n+1)•a = n•a+a := by
  simp
  ring_nf

protected theorem zsmul_zero {B : Type u} {V : Type v} [Field V] {d : dimension B V} (a : PhysicalVariable d) : (0:ℤ)•a = 0 := by
  simp

protected theorem zsmul_succ {B : Type u} {V : Type v} [Field V] {d : dimension B V} (n : ℕ) (a : PhysicalVariable d) : ((n.succ):ℤ)•a = (n:ℤ)•a+a := by
  simp
  ring_nf

protected theorem zsmul_neg {B : Type u} {V : Type v} [Field V] {d : dimension B V} (n : ℕ) (a : PhysicalVariable d) : ((Int.negSucc n))• a = -(((n.succ):ℤ)•a) := by
  simp
  ring_nf

protected theorem one_pow {B : Type u} {V : Type v} [Field V] {d : dimension B V} (n : ℕ) : (1 : PhysicalVariable d).Pow n = 1 := by
  simp



instance {B : Type u} {V : Type v} [Field V] {d : dimension B V} : AddCommGroup (PhysicalVariable d) where
  add := PhysicalVariable.Add
  add_assoc := PhysicalVariable.add_assoc
  zero := 0
  zero_add := PhysicalVariable.zero_add
  add_zero := PhysicalVariable.add_zero
  add_comm := PhysicalVariable.add_comm
  nsmul := PhysicalVariable.smul
  nsmul_zero := PhysicalVariable.nsmul_zero
  nsmul_succ := PhysicalVariable.nsmul_succ
  neg a := -a
  sub := PhysicalVariable.Sub
  zsmul := PhysicalVariable.smul
  zsmul_zero' := PhysicalVariable.zsmul_zero
  zsmul_succ' := PhysicalVariable.zsmul_succ
  zsmul_neg' := PhysicalVariable.zsmul_neg
  sub_eq_add_neg := PhysicalVariable.sub_eq_add_neg
  neg_add_cancel := PhysicalVariable.neg_add_cancel

end PhysicalVariable

/-!
### Units
-/
namespace Units
open PhysicalVariable
def casesium133GroundStateHyperfineOscillationDuration {B : Type u} {V : Type v} [Field V] [HasBaseTime B] :
PhysicalVariable (dimension.time B V) := ⟨1⟩

def second (B : Type u) (V : Type v) [Field V] [HasBaseTime B] : PhysicalVariable (dimension.time B V) := 9192631770•casesium133GroundStateHyperfineOscillationDuration

def meter (B : Type u) (V : Type v) [Field V] [HasBaseLength B] : PhysicalVariable (dimension.length B V) := ⟨1⟩

def kilogram (B : Type u) (V : Type v) [Field V] [HasBaseMass B] : PhysicalVariable (dimension.mass B V) := ⟨1⟩

def ampere (B : Type u) (V : Type v) [Field V] [HasBaseCurrent B] : PhysicalVariable (dimension.current B V) := ⟨1⟩

def kelvin (B : Type u) (V : Type v) [Field V] [HasBaseTemperature B] : PhysicalVariable (dimension.temperature B V) := ⟨1⟩

def mole (B : Type u) (V : Type v) [Field V] [HasBaseAmount B] : PhysicalVariable (dimension.amount B V) := ⟨1⟩

def candela (B : Type u) (V : Type v) [Field V] [HasBaseLuminosity B] : PhysicalVariable (dimension.luminosity B V) := ⟨1⟩

def SpeedOfLight (B : Type u) (V : Type v) [Field V]   [HasBaseLength B] [HasBaseTime B] : PhysicalVariable (dimension.length B V / dimension.time B V) :=
  299792458 • meter B V/second B V

def PlancksConstant (B : Type u) (V : Type v) [Field V] [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] [SMul Float V]:
  PhysicalVariable (dimension.mass B V * dimension.length B V ^ 2 / dimension.time B V) :=
  6.62607015e-34•(kilogram B V * (meter B V).Pow 2 / second B V)

def ElementaryCharge (B : Type u) (V : Type v) [Field V] [HasBaseCurrent B] [HasBaseTime B] [SMul Float V]:
  PhysicalVariable (dimension.current B V * dimension.time B V) :=
  1.602176634e-19 • (ampere B V * second B V)

def BoltzmannConstant (B : Type u) (V : Type v) [Field V]
  [HasBaseLength B] [HasBaseTime B] [HasBaseTemperature B] [SMul Float V]:
  PhysicalVariable (dimension.length B V ^ 2 / (dimension.time B V ^ 2 * dimension.temperature B V))  :=
  1.380649e-23 • ((meter B V).Pow (2 : ℕ) / ((second B V).Pow 2 * kelvin B V))

def AvogadrosNumber (B : Type u) (V : Type v) [Field V] [HasBaseAmount B] [Pow V V] [SMul Float V]:
  PhysicalVariable ((dimension.amount B V) ^(-1:ℤ)) :=
  6.02214076e23 • (mole B V).Pow (-1:ℤ)

def steradian (B : Type u) (V : Type v) [Field V] [HasBaseLength B] [Pow V V]  :
  PhysicalVariable (dimension.dimensionless B V) :=
  1 • ↑((meter B V).Pow 2 / (meter B V).Pow 2)

-- redone once you define EM spectrum
def MonochromaticRadiation540THz (B : Type u) (V : Type v) [Field V] [Pow V V]
  [HasBaseLength B] [HasBaseTime B] [HasBaseMass B] [HasBaseLuminosity B] :
  PhysicalVariable (dimension.luminosity B V / (dimension.mass B V * dimension.length B V ^ 2 * dimension.time B V ^ 3)) :=
  683 • ↑(candela B V * steradian B V)/ (kilogram B V * (meter  B V).Pow 2 * (second B V).Pow 3)

def centimeter (B : Type u) (V : Type v) [Field V] [HasBaseLength B] :
  PhysicalVariable (dimension.length B V) :=
  (1/100)•meter B V

def inch (B : Type u) (V : Type v) [Field V] [HasBaseLength B] :
  PhysicalVariable (dimension.length B V) :=
  (100/254) • centimeter B V

def millisecond (B : Type u) (V : Type v) [Field V] [HasBaseTime B] :
  PhysicalVariable (dimension.time B V) :=
  (1/100) • second B V
