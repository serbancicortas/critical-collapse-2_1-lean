module

public import CriticalCollapse.Proofs.B0ChainA.JetGeometry
public import CriticalCollapse.Proofs.B0ChainA.JetTransport
public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51

/-- Graph node B0-IN51, derivative-convention helper (BRANCH-ZERO
L.146-158; P52-GAPS L.245-273): the source u-slice mixed derivatives
equal the V-words of the mixed equation on the entire exterior, including
all four edges. The equations supply the highest orders, so no extra
scalar C4 or radius C5 regularity is assumed. -/
theorem exterior_mixed_words {a T Λ : ℝ} (ha : a < 0) (hT : 0 < T)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico a 0 ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Ico a 0 ×ˢ Icc 0 T, 0 < r p) :
    let D := Ico a 0 ×ˢ Icc 0 T
    let I := Ico a 0
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ p ∈ D,
      Cm232.mixedV I D m φ p =
        (partialV D)^[m-1] (partialU D (partialV D φ)) p ∧
      Cm232.mixedV I D m (fun q => Real.log (Ω q)) p =
        (partialV D)^[m-1] (partialU D (partialV D (fun q => Real.log (Ω q)))) p) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ p ∈ D,
      Cm232.mixedV I D m r p =
        (partialV D)^[m-1] (partialU D (partialV D r)) p) ∧
    (∀ p ∈ D, Cm232.mixedV I D 0 r p = partialU D r p) := by
  let Q : Rectangle := {
    I := Ico a 0
    J := Icc 0 T
    ordI := ordConnected_Ico
    ordJ := ordConnected_Icc
    nontrivialI := ⟨a,⟨le_rfl,ha⟩,a/2,⟨by linarith,by linarith⟩,by linarith⟩
    nontrivialJ := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ }
  have hi : UniqueDiffOn ℝ Q.I := uniqueDiffOn_Ico a 0
  have h : Inputs Q Λ r (fun q => Real.log (Ω q)) φ := inputs_of_solution hs hr
  have ht := b0Jet_transport_onRectangle h
  have transfer (f H : ℝ × ℝ → ℝ) (m : ℕ) {p : ℝ × ℝ}
      (hp : p ∈ Q.domain)
      (he : EqOn (partialU Q.domain (partialV Q.domain f)) H Q.domain)
      (hd : HasDerivWithinAt (fun u => (partialV Q.domain)^[m] f (u,p.2))
        ((partialV Q.domain)^[m-1] H p) Q.I p.1) :
      Cm232.mixedV Q.I Q.domain m f p =
        (partialV Q.domain)^[m-1] (partialU Q.domain (partialV Q.domain f)) p := by
    exact (hd.derivWithin (hi p.1 hp.1)).trans
      (Calc.iterate_partialV_congr (m-1) he hp).symm
  refine ⟨?_,?_,?_⟩
  · intro m hm hm3 p hp
    exact ⟨transfer φ (G Q r φ) m hp h.scalar_eq ((ht.1 m hm hm3 p hp).1),
      transfer (fun q => Real.log (Ω q)) (HL Q Λ (fun q => Real.log (Ω q)) φ)
        m hp h.lapse_eq ((ht.1 m hm hm3 p hp).2)⟩
  · intro m hm hm4 p hp
    exact transfer r (HR Λ (fun q => Real.log (Ω q)) r) m hp h.radius_eq
      (ht.2.1 m hm hm4 p hp)
  · intro p hp
    exact Cm232.mixedV_eq_partialU hi Q.unique
      (hs.2.2.2.1.of_le (by norm_num)) hp

end CriticalCollapse.B0ChainA
