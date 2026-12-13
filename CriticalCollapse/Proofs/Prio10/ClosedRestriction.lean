module

public import CriticalCollapse.Proofs.Prio10.Endpoint
public import CriticalCollapse.Proofs.RiiOwnerB.RegionExtension
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Prio10

open Set

/-- BD-GBAR and BD-NPHI background passage (arXiv v1 L.1743–1759):
continuous inequalities on the frozen Region II extend to its missing top
edge. The lower boundary and the left boundary are retained. -/
theorem regionII_closed_inequality {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hg : ContinuousOn g (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hfg : ∀ p ∈ regionIIV n c Λ uIn, f p ≤ g p) :
    ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, f p ≤ g p := by
  obtain ⟨_, hneg, _, hP, hQ⟩ := RiiOwnerB.regionIIV_strip_geometry hn hc hΛ (uIn := uIn)
  intro p hp
  have hp' := hp
  rw [hQ] at hp'
  let b := coordV n (vCurve c Λ p.1)
  have hb : b < 0 := hneg p.1 hp'.1
  have hmap : MapsTo (fun x => (p.1, x)) (Icc b 0)
      (regionIIV n c Λ uIn ∪ coneC0Minus uIn) := by
    intro x hx
    rw [hQ]
    exact ⟨hp'.1, hx⟩
  have hcl : closure (Ico b (0 : ℝ)) = Icc b 0 := closure_Ico hb.ne
  apply le_on_closure (s := Ico b 0)
    (f := fun x => f (p.1, x)) (g := fun x => g (p.1, x))
  · intro x hx
    apply hfg (p.1, x)
    rw [hP]
    exact ⟨hp'.1, hx⟩
  · rw [hcl]
    exact hf.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  · rw [hcl]
    exact hg.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  · rw [hcl]
    exact hp'.2

/-- BD-DEC background chart agreement: agreement of fields on
a subset with unique derivatives identifies their frozen incoming derivatives. -/
theorem partialU_eq_of_extension {P Q : Set (ℝ × ℝ)} {f F : ℝ × ℝ → ℝ}
    (hPQ : P ⊆ Q) (hP : UniqueDiffOn ℝ P) (he : EqOn F f P)
    (hF : DifferentiableOn ℝ F Q) : EqOn (partialU P f) (partialU Q F) P := by
  intro p hp
  rw [← DoubleNull.partialU_congr he hp]
  exact Model2.partialU_subset hPQ hP hp (hF p (hPQ hp))

/-- BD-DEC background chart agreement: the outgoing frozen
partial agrees under a classical extension, including the matching curve. -/
theorem partialV_eq_of_extension {P Q : Set (ℝ × ℝ)} {f F : ℝ × ℝ → ℝ}
    (hPQ : P ⊆ Q) (hP : UniqueDiffOn ℝ P) (he : EqOn F f P)
    (hF : DifferentiableOn ℝ F Q) : EqOn (partialV P f) (partialV Q F) P := by
  intro p hp
  rw [← DoubleNull.partialV_congr he hp]
  exact Model2.partialV_subset hPQ hP hp (hF p (hPQ hp))

/-- BD-NPHI background chart agreement (arXiv v1 L.1757): the mixed scalar
partial is preserved by extension; no mixed-derivative equality is assumed. -/
theorem partialU_partialV_eq_of_extension {P Q : Set (ℝ × ℝ)} {f F : ℝ × ℝ → ℝ}
    (hPQ : P ⊆ Q) (hP : UniqueDiffOn ℝ P) (hQ : UniqueDiffOn ℝ Q)
    (he : EqOn F f P) (hF : ContDiffOn ℝ 2 F Q) :
    EqOn (partialU P (partialV P f)) (partialU Q (partialV Q F)) P := by
  have hV := partialV_eq_of_extension hPQ hP he (hF.differentiableOn (by norm_num))
  exact partialU_eq_of_extension hPQ hP hV.symm
    ((Calc.contDiffOn_partialV hQ hF).differentiableOn (by norm_num))

end CriticalCollapse.Prio10
