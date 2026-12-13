module

public import CriticalCollapse.Proofs.Gt22Fp166.WordSwap
public import CriticalCollapse.Proofs.Gt36Q.Gluing
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
public import CriticalCollapse.Proofs.P66ExtA.DevelopmentIdentification

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set Geom LocRi191
set_option autoImplicit false

/-- Graph node P66-APP (P66-BOOTSTRAP §0.3 and P66-CORNER C2):
the transported transverse jets at the common ray suffice to paste the connected
lower mixed domain to the exterior rectangle with full regularity. -/
theorem exteriorSeam_pasteField {a b seam top : ℝ}
    (hab : a < b) (hb : b < seam) (hW : seam < top)
    {f g : ℝ × ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (kM a b seam))
    (hg : ContDiffOn ℝ k g (kR a b seam top))
    (hjets : ∀ j ≤ k, ∀ u ∈ Icc a b,
      ((partialV (kM a b seam))^[j] f) (u,seam) =
        ((partialV (kR a b seam top))^[j] g) (u,seam)) :
    ∃ F : ℝ × ℝ → ℝ,
      EqOn F f (kM a b seam) ∧ EqOn F g (kR a b seam top) ∧
      ContDiffOn ℝ k F (kM a b top) := by
  let S := kM a b seam
  let R := kR a b seam top
  let T := Prod.swap ⁻¹' S
  let Q := Prod.swap ⁻¹' R
  have hQ : Q = Icc seam top ×ˢ Icc a b := by ext p; exact and_comm
  have hTc : Convex ℝ T := by
    intro x hx y hy s t hs ht hst
    change a ≤ x.2 ∧ x.2 ≤ b ∧ x.2 ≤ x.1 ∧ x.1 ≤ seam at hx
    change a ≤ y.2 ∧ y.2 ≤ b ∧ y.2 ≤ y.1 ∧ y.1 ≤ seam at hy
    change a ≤ s*x.2+t*y.2 ∧ s*x.2+t*y.2 ≤ b ∧
      s*x.2+t*y.2 ≤ s*x.1+t*y.1 ∧ s*x.1+t*y.1 ≤ seam
    have hsplit (z : ℝ) : s*z+t*z = z := by rw [← add_mul, hst, one_mul]
    refine ⟨?_,?_,add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 hs)
      (mul_le_mul_of_nonneg_left hy.2.2.1 ht),?_⟩
    · simpa only [hsplit] using add_le_add (mul_le_mul_of_nonneg_left hx.1 hs)
        (mul_le_mul_of_nonneg_left hy.1 ht)
    · simpa only [hsplit] using add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hs)
        (mul_le_mul_of_nonneg_left hy.2.1 ht)
    · simpa only [hsplit] using add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 hs)
        (mul_le_mul_of_nonneg_left hy.2.2.2 ht)
  have hTclosed : IsClosed T := (isClosed_kM a b seam).preimage continuous_swap
  have hTi : (interior T).Nonempty := by
    have hsub : Ioo b seam ×ˢ Ioo a b ⊆ T := by
      intro p hp
      exact ⟨hp.2.1.le,hp.2.2.le,hp.2.2.le.trans hp.1.1.le,hp.1.2.le⟩
    exact ((nonempty_Ioo.mpr hb).prod (nonempty_Ioo.mpr hab)).mono
      ((isOpen_Ioo.prod isOpen_Ioo).subset_interior_iff.mpr hsub)
  have hTu : UniqueDiffOn ℝ T := uniqueDiffOn_convex hTc hTi
  have hQclosed : IsClosed Q := hQ ▸ isClosed_Icc.prod isClosed_Icc
  have hQu : UniqueDiffOn ℝ Q := hQ ▸ (uniqueDiffOn_Icc hW).prod (uniqueDiffOn_Icc hab)
  have hTd : T ⊆ closure (interior T) := by
    rw [hTc.closure_interior_eq_closure_of_nonempty_interior hTi, hTclosed.closure_eq]
  have hQd : Q ⊆ closure (interior Q) := by
    rw [hQ, interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
      closure_Ioo hW.ne, closure_Ioo hab.ne]
  have hinterface : T ∩ Q = {p : ℝ × ℝ | p.1 = seam ∧ p.2 ∈ Icc a b} := by
    ext p
    change (a ≤ p.2 ∧ p.2 ≤ b ∧ p.2 ≤ p.1 ∧ p.1 ≤ seam) ∧
      (p.2 ∈ Icc a b ∧ p.1 ∈ Icc seam top) ↔ _
    constructor
    · exact fun h => ⟨le_antisymm h.1.2.2.2 h.2.2.1,h.2.1⟩
    · rintro ⟨h,hu⟩
      refine ⟨⟨hu.1,hu.2,?_,h.le⟩,hu,h.ge,?_⟩
      · rw [h]; exact hu.2.trans hb.le
      · rw [h]; exact hW.le
  have cs : ContDiff ℝ k (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hf' := hf.comp cs.contDiffOn (show MapsTo Prod.swap T S from fun _ hp => hp)
  have hg' := hg.comp cs.contDiffOn (show MapsTo Prod.swap Q R from fun _ hp => hp)
  obtain ⟨F,eT,eQ,hF⟩ := Gt36Q.Gluing.gt20_piecewise_of_normalJets hab hTclosed hQclosed hTu hQu hTd hQd
    hinterface hf' hg' (by
      intro j hj u hu
      have h0T : (seam,u) ∈ T := ⟨hu.1,hu.2,hu.2.trans hb.le,le_rfl⟩
      have h0Q : (seam,u) ∈ Q := ⟨hu,le_rfl,hW.le⟩
      have hleft := Gt22Fp166.gt22_pure_swap (D := S) (f := f)
        (gtContU_uniqueDiff_kM hab hb) hTu j (hf.of_le (by exact_mod_cast hj)) h0T
      have hright := Gt22Fp166.gt22_pure_swap (D := R) (f := g)
        ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)) hQu j
        (hg.of_le (by exact_mod_cast hj)) h0Q
      exact hleft.trans ((hjets j hj u hu).trans hright.symm))
  have hmap : MapsTo Prod.swap (kM a b top) (T ∪ Q) := by
    intro p hp
    change a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ p.2 ∧ p.2 ≤ top at hp
    by_cases h : p.2 ≤ seam
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,le_of_not_ge h,hp.2.2.2⟩
  exact ⟨F ∘ Prod.swap, fun p hp => by simpa [Function.comp_def] using eT (show p.swap ∈ T by simpa [T] using hp),
    fun p hp => by simpa [Function.comp_def] using eQ (show p.swap ∈ Q by simpa [Q] using hp),
    hF.comp cs.contDiffOn hmap⟩

end CriticalCollapse.P66ExtA
