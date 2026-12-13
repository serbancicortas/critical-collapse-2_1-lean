module

public import CriticalCollapse.Proofs.Rs264.Existence
public import CriticalCollapse.Proofs.Rs264.Uniqueness

@[expose] public section
namespace CriticalCollapse.Rs264
open Set DoubleNull CentreExt YClass Rho254 GtMisc

/-- Graph node GT-CT-RS (corrected gauge factor; capped local reach
): induced Y data at an outgoing segment give
the unique C2 regular-centre solution on the precise restart triangle,
agreement throughout its intersection with D, and a development on D'
that retains the original data and fields. Uniqueness is in the inherited
global chart: both radius and scalar cone traces are prescribed by D.
All constants are the landed MAIN constants at (Lambda,alpha,M), before
the segment or datum is used. Classical regularity uses ContDiffOn. -/
theorem gtCtRs {Λ α M R a l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (_ha : a ∈ Ico 0 (2*R)) (hl : 0 < l)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hpos : ∀ v ∈ Icc a (a+l), 0 < partialV D r (a,v))
    (hY : MemY α (r (a,a+l)) (coneDatum r φ a l))
    (hM : yNorm α (r (a,a+l)) (coneDatum r φ a l) ≤ M) :
    let c := gaugeFactor D r a l
    let l' := min l (c*v0 Λ α M)
    0 < l' ∧ l' ≤ l ∧
    ∃ Ωn rn φn : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle a (a+l')) Ωn rn φn ∧
      HasRegularCentreOn Λ (centreTriangle a (a+l')) centerLine Ωn rn ∧
      (∀ p ∈ D ∩ centreTriangle a (a+l'), Ωn p = Ω p ∧ rn p = r p ∧ φn p = φ p) ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (centreTriangle a (a+l')) Ω' r' φ' →
        HasRegularCentreOn Λ (centreTriangle a (a+l')) centerLine Ω' r' →
        (∀ v ∈ Icc a (a+l'), r' (a,v) = r (a,v) ∧ φ' (a,v) = φ (a,v)) →
        EqOn (fieldTuple Ωn rn φn) (fieldTuple Ω' r' φ') (centreTriangle a (a+l'))) ∧
      ∃ Ωg rg φg : ℝ × ℝ → ℝ,
        IsDevelopment 2 Λ R d (restartDomain D R a (a+l')) Ωg rg φg ∧
        EqOn Ωg Ω D ∧ EqOn rg r D ∧ EqOn φg φ D ∧
        EqOn Ωg Ωn (centreTriangle a (a+l')) ∧
        EqOn rg rn (centreTriangle a (a+l')) ∧ EqOn φg φn (centreTriangle a (a+l')) := by
  dsimp only
  let c := gaugeFactor D r a l
  let l' := min l (c*v0 Λ α M)
  let b := a+l'
  let h := fun v => 2*r (a,v)
  let hi := Function.invFunOn h (Icc a (a+l))
  obtain ⟨hlen,hle,Ωn,rn,φn,hs,hc,heq,hglue⟩ :=
    gtCtRs_existence hd hΛ hα hl hS hpos hY hM
  change 0 < l' at hlen
  change l' ≤ l at hle
  change IsDoubleNullSolution 2 Λ (centreTriangle a b) Ωn rn φn at hs
  change HasRegularCentreOn Λ (centreTriangle a b) centerLine Ωn rn at hc
  change ∀ p ∈ D ∩ centreTriangle a b, Ωn p = Ω p ∧ rn p = r p ∧ φn p = φ p at heq
  have hab : a < b := by dsimp [b]; linarith
  have hbl : b ≤ a+l := by dsimp [b]; linarith
  obtain ⟨hI,hzero,_,_,hdatum⟩ := gtCtRs_coneChart hd hl hS hpos
  change IsIncrDiffeoOn 3 h hi (Icc a (a+l)) (h '' Icc a (a+l)) at hI
  change h a = 0 at hzero
  have hvI (v : ℝ) (hv : v ∈ Icc a b) : v ∈ Icc a (a+l) := ⟨hv.1,hv.2.trans hbl⟩
  have hcone (v : ℝ) (hv : v ∈ Icc a b) :
      rn (a,v) = r (a,v) ∧ φn (a,v) = φ (a,v) :=
    (heq (a,v) ⟨hS v (hvI v hv),le_rfl,hv.1,hv.2⟩).2
  have hrn (v : ℝ) (hv : v ∈ Icc a b) : rn (a,v) = h v/2 := by
    rw [(hcone v hv).1]
    dsimp [h]
    ring
  have hφn (v : ℝ) (hv : v ∈ Icc a b) : φn (a,v) = coneDatum r φ a l (h v/2) := by
    rw [(hcone v hv).2]
    change φ (a,v) = coneDatum r φ a l (2*r (a,v)/2)
    rw [show 2*r (a,v)/2 = r (a,v) by ring]
    exact (hdatum v (hvI v hv)).symm
  refine ⟨hlen,hle,Ωn,rn,φn,hs,hc,heq,?_,hglue⟩
  intro Ω' r' φ' hs' hc' hdata
  apply gtCtRs_triangleUnique hI hab hbl hzero hs hc hrn hφn hs' hc'
  · intro v hv
    rw [(hdata v hv).1]
    dsimp [h]
    ring
  · intro v hv
    rw [(hdata v hv).2]
    change φ (a,v) = coneDatum r φ a l (2*r (a,v)/2)
    rw [show 2*r (a,v)/2 = r (a,v) by ring]
    exact (hdatum v (hvI v hv)).symm

end CriticalCollapse.Rs264
