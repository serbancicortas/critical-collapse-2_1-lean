module

public import CriticalCollapse.Proofs.BnChainB.CommonConeJetBounds
public import CriticalCollapse.Proofs.BnChainC.Step5Polygon
public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set B0 Elem NCData BnChainA Bnc181 BnChainB BnChainC Geom GGGou2

/-- BNC-08#step-5. The third outgoing derivative of log lapse on the
closed second strip is bounded by the Def. 6.1 cone trace and the
scalar and second-lapse rows of (D). -/
theorem bnc08Step5
    {n : ℕ} {Λ a V0 εa εb vStar : ℝ} {X : ℝ → ℝ}
    {Ωb rb φb : ℝ × ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (ha : a < 0) :
    let J := Icc εa εb
    let H := bnc01CommonCoordinate n vStar
    let Db := kM a (uEps εa) (H V0)
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let z := fun ε => H (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
    let Q := fun ε => Icc a (uEps ε) ×ˢ Icc (z ε) (H 0)
    (∀ ε ∈ J, a < uEps ε ∧ uEps ε < 0 ∧ uEps ε < z ε ∧ z ε < H 0 ∧ H 0 ≤ X ε) →
    IsDoubleNullSolution 3 Λ Db Ωb rb φb →
    (∀ p ∈ Db, 0 < partialV Db rb p) →
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ ε ∈ J, ∀ p ∈ D ε, p.1 < p.2 → 0 < r ε p) →
    (∀ ε ∈ J, ∀ x ∈ Icc (uEps ε) (X ε), (uEps ε,x) ∈ Db ∧
      r ε (uEps ε,x) = rb (uEps ε,x) ∧ φ ε (uEps ε,x) = (1-ε)*φb (uEps ε,x)) →
    (∀ ε ∈ J, Ωb (uEps ε,uEps ε) = 1 ∧ Ω ε (uEps ε,uEps ε) = 1 ∧
      partialV Db rb (uEps ε,uEps ε) = 1/2) →
    (∃ C ≥ 0, ∀ ε ∈ J, ∀ p ∈ Q ε,
      (∀ j ≤ 2, |partialU (Q ε) ((partialV (Q ε))^[j] (φ ε)) p| ≤ C) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (Q ε))^[j] (φ ε)) p| ≤ C) ∧
      |partialV (Q ε) (partialV (Q ε) (Ω ε)) p| ≤ C) →
    ∃ B > 0, ∀ ε ∈ J, ∀ p ∈ D ε, z ε ≤ p.2 → p.2 ≤ H 0 →
      |((partialV (D ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤ B := by
  intro J H Db D z Q hGeo hBg hSlope hs hPos hTrace hVertex hD
  have hSub (ε : ℝ) (he : ε ∈ J) : Q ε ⊆ D ε := fun p hp =>
    ⟨hp.1.1,hp.1.2,(hp.1.2.trans (hGeo ε he).2.2.1.le).trans hp.2.1,
      hp.2.2.trans (hGeo ε he).2.2.2.2⟩
  obtain ⟨A,hA,hData⟩ := bncdTU_common_cone_jet_bounds
    (P := Db) (D := D) (v := uEps) (z := z) (X := X)
    isCompact_Icc (isCompact_kM _ _ _) hBg hSlope
    (fun ε he => ⟨(hGeo ε he).2.2.1.le,(hGeo ε he).2.2.2.1.trans_le (hGeo ε he).2.2.2.2⟩)
    hs (fun ε he x hx => ⟨(hTrace ε he x hx).1,(hGeo ε he).1.le,le_rfl,hx.1,hx.2⟩)
    (fun ε he x hx => (hTrace ε he x hx).2) hVertex
  obtain ⟨C,hC,hRows⟩ := hD
  have hSource : 0 ≤ 4*C^2+|Λ|/2*C :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg C))
      (mul_nonneg (div_nonneg (abs_nonneg Λ) (by norm_num)) hC)
  refine ⟨A+(4*C^2+|Λ|/2*C)*(-a),
    add_pos_of_pos_of_nonneg hA (mul_nonneg hSource (neg_pos.mpr ha).le),?_⟩
  intro ε he p hp hzp hp0
  have hleft := (hGeo ε he).1
  have hright := (hGeo ε he).2.2.2.1
  have hq : UniqueDiffOn ℝ (Q ε) := (uniqueDiffOn_Icc hleft).prod (uniqueDiffOn_Icc hright)
  have hqSol := Model2.isDoubleNullSolution_mono (hs ε he) (hSub ε he) hq
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (Ω ε p)) (D ε) :=
    (hs ε he).2.2.1.log (fun p hp => ((hs ε he).2.2.2.2.2.1 p hp).ne')
  have hTransfer (x : ℝ × ℝ) (hx : x ∈ Q ε) :
      ((partialV (Q ε))^[3] (fun q => Real.log (Ω ε q))) x =
      ((partialV (D ε))^[3] (fun q => Real.log (Ω ε q))) x :=
    GtCore148.gt22_words_subset (hSub ε he) hq (hs ε he).2.1 [false,false,false] hlog hx
  have hClamp (q : ℝ × ℝ) (hq' : q ∈ Q ε) (j : ℕ) (hj : j ≤ 2) :
      ((partialV (Q ε))^[j] (partialU (Q ε) (φ ε))) q =
        partialU (Q ε) ((partialV (Q ε))^[j] (φ ε)) q := by
    apply bnc08_step5_mixed_order hqSol _ hq' hj
    dsimp only [Q]
    rw [interior_prod_eq,closure_prod_eq,interior_Icc,interior_Icc,
      closure_Ioo hleft.ne,closure_Ioo hright.ne]
  have hInitial (x : ℝ) (hx : x ∈ Icc (z ε) (H 0)) :
      |((partialV (Q ε))^[3] (fun p => Real.log (Ω ε p))) (uEps ε,x)| ≤ A := by
    rw [hTransfer _ ⟨⟨hleft.le,le_rfl⟩,hx⟩]
    have hh := hData ε he x ⟨hx.1,hx.2.trans (hGeo ε he).2.2.2.2⟩ 3 le_rfl
    linarith only [hh,abs_nonneg (((partialV (D ε))^[3] (r ε)) (uEps ε,x)),
      abs_nonneg (((partialV (D ε))^[3] (φ ε)) (uEps ε,x))]
  have hpQ : p ∈ Q ε := ⟨⟨hp.1,hp.2.1⟩,hzp,hp0⟩
  rw [← hTransfer _ hpQ]
  exact bnc08_step5_rectangle hleft hright hC (by linarith [(hGeo ε he).2.1]) hqSol
    (fun q hq' => hPos ε he q (hSub ε he hq')
      ((hq'.1.2.trans_lt (hGeo ε he).2.2.1).trans_le hq'.2.1))
    (fun q hq' j hj => by rw [hClamp q hq' j hj]; exact (hRows ε he q hq').1 j hj)
    (fun q hq' => (hRows ε he q hq').2.1) (fun q hq' => (hRows ε he q hq').2.2)
    hInitial p hpQ

end CriticalCollapse.FrontierBNC
