module

public import CriticalCollapse.Proofs.Skel.RR_F1_L4
public import CriticalCollapse.Proofs.Rrx294.ApproximateFields

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.Skel.RR65N
open Set

inductive Atom where
  | phi | radius | logLapse | duPhi | duRadius | gamma

def tag : Atom → RR65SeamRead
  | .phi      => .tangential .scalar 0
  | .radius   => .tangential .radius 0
  | .logLapse => .tangential .logLapse 0
  | .duPhi    => .tangential .scalar 1
  | .duRadius => .tangential .radius 1
  | .gamma    => .bondiInvariant

noncomputable def value (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : Atom → ℝ
  | .phi      => φ p
  | .radius   => r p
  | .logLapse => Real.log (Ω p)
  | .duPhi    => partialU D φ p
  | .duRadius => partialU D r p
  | .gamma    => Ω p / partialV D r p

inductive Stage where | seed | matchValues | boot | point
  deriving DecidableEq
inductive Run where | dispersion | estimates

abbrev arity : Stage → Nat
  | .seed => 1
  | .matchValues => 3
  | .boot => 4
  | .point => 3

def ports : (s : Stage) → Fin (arity s) → Atom
  | .seed        => ![Atom.phi]
  | .matchValues => ![Atom.logLapse, Atom.radius, Atom.phi]
  | .boot        => ![Atom.duPhi, Atom.radius, Atom.duRadius, Atom.gamma]
  | .point       => ![Atom.duPhi, Atom.radius, Atom.duRadius]

def stages : Run → List Stage
  | .dispersion => [.seed, .matchValues, .boot]
  | .estimates  => [.seed, .boot, .point]

def footprint (k : Run) : Set RR65SeamRead :=
  {x | ∃ s ∈ stages k, ∃ i : Fin (arity s), tag (ports s i) = x}

def observe (s : Stage) (q : Atom → ℝ) : Fin (arity s) → ℝ :=
  fun i => q (ports s i)

def readFor (k : Run) (s : Stage) (hs : s ∈ stages k)
    (q : (a : Atom) → tag a ∈ footprint k → ℝ) : Fin (arity s) → ℝ :=
  fun i => q (ports s i) ⟨s, hs, i, rfl⟩

def bootRows (s a ρ CI A C0 ga : ℝ) (x : Fin 4 → ℝ) : Prop :=
  |x 0| ≤ CI*|s|^(-1 : ℝ) ∧ |x 1-|s|/2| ≤ A*|s|^(a+2) ∧
  |x 2+1/2| ≤ A*|s|^2 ∧ |Real.log (x 3/ga)| ≤ C0*|s|^ρ

def pointRows (s a C : ℝ) (x : Fin 3 → ℝ) : Prop :=
  |x 0| ≤ C*|s|^(-1 : ℝ) ∧ |x 1-|s|/2| ≤ C*|s|^(a+2) ∧
  |x 2+1/2| ≤ C*|s|^2

end CriticalCollapse.Skel.RR65N

namespace CriticalCollapse.Skel.RR65N
open Set Rrx294

/-- RR-65-N-INPUTS. -/
def InputSpec : Prop :=
  ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    (∀ (k : Run) (t V : ℝ) (p : ℝ × ℝ),
      stripPhiA t V φ p =
        readFor k .seed (by cases k <;> decide) (fun a _ => value D Ω r φ (p.1,V) a) 0 +
        Real.sqrt (|t|/|p.1|) * (φ (t,p.2) - readFor k .seed (by cases k <;> decide) (fun a _ => value D Ω r φ (t,V) a) 0)) ∧
    (∀ p, 0 < Ω p →
      let x := readFor .dispersion .matchValues (by decide) (fun a _ => value D Ω r φ p a)
      (Real.exp (x 0), x 1, x 2) = (Ω p, r p, φ p)) ∧
    (∀ (k : Run) (p : ℝ × ℝ) (a ρ CI A C0 ga : ℝ),
      bootRows p.1 a ρ CI A C0 ga (readFor k .boot (by cases k <;> decide) (fun b _ => value D Ω r φ p b)) ↔
        |partialU D φ p| ≤ CI*|p.1|^(-1 : ℝ) ∧ |r p-|p.1|/2| ≤ A*|p.1|^(a+2) ∧
        |partialU D r p+1/2| ≤ A*|p.1|^2 ∧
        |Real.log ((Ω p/partialV D r p)/ga)| ≤ C0*|p.1|^ρ) ∧
    (∀ (p : ℝ × ℝ) (a C : ℝ),
      pointRows p.1 a C (readFor .estimates .point (by decide) (fun b _ => value D Ω r φ p b)) ↔
        |partialU D φ p| ≤ C*|p.1|^(-1 : ℝ) ∧ |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2)

end CriticalCollapse.Skel.RR65N

namespace CriticalCollapse.Skel

/-- Graph node RR-65-N-INPUTS: an alias of `RR65N.InputSpec` with the same statement. -/
def RR_65_N_INPUTS : Prop := RR65N.InputSpec

end CriticalCollapse.Skel
