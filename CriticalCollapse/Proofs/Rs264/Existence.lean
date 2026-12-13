module

public import CriticalCollapse.Proofs.Rs264.Solve
public import CriticalCollapse.Proofs.Rs264.Agreement
public import CriticalCollapse.Proofs.Rs264.Glue

@[expose] public section
namespace CriticalCollapse.Rs264
open Set DoubleNull CentreExt YClass Rho254

/-- Graph node GT-CT-RS: the unique-radius
local MAIN solution pulls back to the precise corrected restart triangle,
agrees with the old solution, and glues to a development extending D.
This export is the existence, agreement and extension part of the node. -/
theorem gtCtRs_existence {Λ α M R a l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hl : 0 < l)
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
  let V := vStar Λ α M (min 1 (r (a,a+l)))
  obtain ⟨hlen,hle,hreach,_,_,_⟩ := gtCtRs_reach hd hΛ hα hl hS hpos hY hM
  change 0 < l' at hlen
  change l' ≤ l at hle
  change h b ≤ V at hreach
  have hab : a < b := by dsimp [b]; linarith
  have hbl : b ≤ a+l := by dsimp [b]; linarith
  obtain ⟨hI,hzero,hρ,_,_⟩ := gtCtRs_coneChart hd hl hS hpos
  change IsIncrDiffeoOn 3 h hi (Icc a (a+l)) (h '' Icc a (a+l)) at hI
  change h a = 0 at hzero
  obtain ⟨_,Ωm,rm,φm,hnew⟩ := gtCtRs_modelSolve hΛ hα hρ hY hM
  change IsDevelopment 2 Λ (V/2) (coneDatum r φ a l) (centreTriangle 0 V) Ωm rm φm at hnew
  let Ωn := fun p : ℝ × ℝ => Ωm (h p.1,h p.2) *
    (derivWithin h (Icc a (a+l)) p.1 * derivWithin h (Icc a (a+l)) p.2)
  let rn := fun p : ℝ × ℝ => rm (h p.1,h p.2)
  let φn := fun p : ℝ × ℝ => φm (h p.1,h p.2)
  have hpull := gtCtRs_pullback hI hab hbl hzero hreach hnew.2.2.2.2.2.1
    (gtCtRs_regularCentre hnew)
  change IsDoubleNullSolution 2 Λ (centreTriangle a b) Ωn rn φn ∧
    HasRegularCentreOn Λ (centreTriangle a b) centerLine Ωn rn at hpull
  have heq := gtCtRs_agreement hd hl hS hpos hab hbl hreach hnew
  change ∀ p ∈ D ∩ centreTriangle a b, Ωn p = Ω p ∧ rn p = r p ∧ φn p = φ p at heq
  exact ⟨hlen,hle,Ωn,rn,φn,hpull.1,hpull.2,heq,
    gtCtRs_glue hd hS hl.le hab hbl hpull.1 hpull.2 heq⟩

end CriticalCollapse.Rs264
