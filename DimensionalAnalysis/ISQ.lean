import DimensionalAnalysis.Basic
/- ### Defining the ISQ ### -/ ---------------------------------------------------------------------

inductive ISQ
| time | length | current | temperature | amount | luminosity | mass
deriving Fintype

instance ISQ.DecidableEq : DecidableEq ISQ
  | ISQ.time, ISQ.time => isTrue rfl
  | ISQ.time, ISQ.length => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.time, ISQ.current => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.time, ISQ.temperature => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.time, ISQ.amount => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.time, ISQ.luminosity => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.time, ISQ.mass => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.length, ISQ.time => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.length, ISQ.length => isTrue rfl
  | ISQ.length, ISQ.current => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.length, ISQ.temperature => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.length, ISQ.amount => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.length, ISQ.luminosity => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.length, ISQ.mass => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.current, ISQ.time => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.current, ISQ.length => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.current, ISQ.current => isTrue rfl
  | ISQ.current, ISQ.temperature => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.current, ISQ.amount => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.current, ISQ.luminosity => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.current, ISQ.mass => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.temperature, ISQ.time => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.temperature, ISQ.length => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.temperature, ISQ.current => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.temperature, ISQ.temperature => isTrue rfl
  | ISQ.temperature, ISQ.amount => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.temperature, ISQ.luminosity => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.temperature, ISQ.mass => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.amount, ISQ.time => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.amount, ISQ.length => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.amount, ISQ.current => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.amount, ISQ.temperature => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.amount, ISQ.amount => isTrue rfl
  | ISQ.amount, ISQ.luminosity => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.amount, ISQ.mass => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.luminosity, ISQ.time => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.luminosity, ISQ.length => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.luminosity, ISQ.current => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.luminosity, ISQ.temperature => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.luminosity, ISQ.amount => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.luminosity, ISQ.luminosity => isTrue rfl
  | ISQ.luminosity, ISQ.mass => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.mass, ISQ.time => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.mass, ISQ.length => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.mass, ISQ.current => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.mass, ISQ.temperature => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.mass, ISQ.amount => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.mass, ISQ.luminosity => isFalse (fun h => ISQ.noConfusion h)
  | ISQ.mass, ISQ.mass => isTrue rfl

instance : HasBaseTime ISQ := {dec := ISQ.DecidableEq, Time := ISQ.time}
instance : HasBaseLength ISQ := {dec := ISQ.DecidableEq, Length := ISQ.length}
instance : HasBaseCurrent ISQ := {dec := ISQ.DecidableEq, Current := ISQ.current}
instance : HasBaseTemperature ISQ := {dec := ISQ.DecidableEq, Temperature := ISQ.temperature}
instance : HasBaseAmount ISQ := {dec := ISQ.DecidableEq, Amount := ISQ.amount}
instance : HasBaseLuminosity ISQ := {dec := ISQ.DecidableEq, Luminosity := ISQ.luminosity}
instance : HasBaseMass ISQ := {dec := ISQ.DecidableEq, Mass := ISQ.mass}

lemma ISQ_length_to_has_length : ISQ.length = HasBaseLength.Length := by rfl
lemma ISQ_time_to_has_time : ISQ.time = HasBaseTime.Time := by rfl
lemma ISQ_current_to_has_current : ISQ.current = HasBaseCurrent.Current := by rfl
lemma ISQ_temperature_to_has_temperature : ISQ.temperature = HasBaseTemperature.Temperature := by rfl
lemma ISQ_amount_to_has_amount : ISQ.amount = HasBaseAmount.Amount := by rfl
lemma ISQ_luminosity_to_has_luminosity : ISQ.luminosity = HasBaseLuminosity.Luminosity := by rfl
lemma ISQ_mass_to_has_mass : ISQ.mass = HasBaseMass.Mass := by rfl

protected def ISQ.repr : ISQ → String
  | ISQ.time => "time"
  | ISQ.length => "length"
  | ISQ.current => "current"
  | ISQ.temperature => "temperature"
  | ISQ.amount => "amount"
  | ISQ.luminosity => "luminosity"
  | ISQ.mass => "mass"
