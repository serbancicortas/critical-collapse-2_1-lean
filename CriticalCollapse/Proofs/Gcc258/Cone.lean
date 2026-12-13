module

public import CriticalCollapse.Proofs.Gcc258.Data

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set LocRi191 GtCore148 C3xCont212

/-- Graph node GT-CONT-C, step 3: actual
positive-width classical strip along the full cone above eta/2, from the
source mixed data alone. Its radius gap is derived by compactness. -/
theorem gtContC_coneStrip {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : MixedData k Λ u₁ uS X₂ η a XL Ω r φ) :
    ∃ uA ∈ Icc (uS-η/2) uS, uA < uS ∧
      ∃ (r₀ : ℝ) (Y : ℝ × ℝ → ℝ × ℝ × ℝ), 0 < r₀ ∧
        IsDoubleNullSolution k Λ (Icc uA uS ×ˢ Icc (uS+η/2) X₂)
          (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2) ∧
        (∀ p ∈ Icc uA uS ×ˢ Icc (uS+η/2) X₂, r₀ ≤ (Y p).1) ∧
        (∀ v ∈ Icc (uS+η/2) X₂, Y (uS,v) = XL v) ∧
        (∀ u ∈ Icc uA uS, Y (u,uS+η/2) =
          (r (u,uS+η/2),Real.log (Ω (u,uS+η/2)),φ (u,uS+η/2))) := by
  have H := gtContC_stripData h
  obtain ⟨r₀,hr₀,_,hrL⟩ := gtContR0_data_gap H
  obtain ⟨uA,huA,hne,Y,hY,hp,hL,hB⟩ := gtContR0_orientedStrip
    (Λ := Λ) H.u_lt.ne' H.xi_lt.ne H.order hr₀
    (by simpa only [uIcc_of_ge H.u_lt.le] using H.bottom)
    (by simpa only [uIcc_of_le H.xi_lt.le] using H.left)
    (by simpa only [uIcc_of_ge H.u_lt.le] using H.radius_bottom)
    (by simpa only [uIcc_of_le H.xi_lt.le] using H.radius_left)
    (by simpa only [uIcc_of_ge H.u_lt.le] using H.ray_bottom)
    (by simpa only [uIcc_of_le H.xi_lt.le] using H.ray_left)
    H.corner (by simpa only [uIcc_of_le H.xi_lt.le] using hrL)
  have hm : uA ∈ Icc (uS-η/2) uS := by simpa only [uIcc_of_ge H.u_lt.le] using huA
  have hu : uA < uS := lt_of_le_of_ne hm.2 hne
  refine ⟨uA,hm,hu,r₀,Y,hr₀,?_,?_,?_,?_⟩
  · simpa only [uIcc_of_ge hu.le,uIcc_of_le H.xi_lt.le] using hY
  · simpa only [uIcc_of_ge hu.le,uIcc_of_le H.xi_lt.le] using hp
  · simpa only [uIcc_of_le H.xi_lt.le] using hL
  · simpa only [uIcc_of_ge hu.le] using hB

/-- Graph node GT-CONT-C, step 3: the constructed
cone strip agrees with the supplied corner solution on the full closed
overlap, including the top and left edges. -/
theorem gtContC_coneCorner_agree {k : ℕ} {Λ u₁ uS X₂ η uA r₀ : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : MixedData k Λ u₁ uS X₂ η a XL Ω r φ)
    (huA : uS-η/2 ≤ uA) (hu : uA < uS)
    {Y : ℝ × ℝ → ℝ × ℝ × ℝ} (hr₀ : 0 < r₀)
    (hY : IsDoubleNullSolution k Λ (Icc uA uS ×ˢ Icc (uS+η/2) X₂)
      (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2))
    (hp : ∀ p ∈ Icc uA uS ×ˢ Icc (uS+η/2) X₂, r₀ ≤ (Y p).1)
    (hL : ∀ v ∈ Icc (uS+η/2) X₂, Y (uS,v) = XL v)
    (hB : ∀ u ∈ Icc uA uS, Y (u,uS+η/2) =
      (r (u,uS+η/2),Real.log (Ω (u,uS+η/2)),φ (u,uS+η/2))) :
    EqOn (fun p => Real.exp (Y p).2.1) Ω
      ((Icc uA uS ×ˢ Icc (uS+η/2) X₂) ∩ Geom.kM (uS-η) uS (uS+η)) ∧
    EqOn (fun p => (Y p).1) r
      ((Icc uA uS ×ˢ Icc (uS+η/2) X₂) ∩ Geom.kM (uS-η) uS (uS+η)) ∧
    EqOn (fun p => (Y p).2.2) φ
      ((Icc uA uS ×ˢ Icc (uS+η/2) X₂) ∩ Geom.kM (uS-η) uS (uS+η)) := by
  have hv : uS+η/2 < uS+η := by linarith [h.eta_pos]
  let Q := Icc uA uS ×ˢ Icc (uS+η/2) (uS+η)
  have hQK : Q ⊆ Geom.kM (uS-η) uS (uS+η) := by
    intro p hp'
    exact ⟨by linarith [hp'.1.1,h.eta_pos],hp'.1.2,
      by linarith [hp'.1.2,hp'.2.1,h.eta_pos],hp'.2.2⟩
  have hQS : Q ⊆ Icc uA uS ×ˢ Icc (uS+η/2) X₂ :=
    fun _ hp' => ⟨hp'.1,hp'.2.1,hp'.2.2.trans h.eta_right⟩
  have hQU : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hys := Model2.isDoubleNullSolution_mono hY hQS hQU
  have hcs := Model2.isDoubleNullSolution_mono h.corner_solution hQK hQU
  have H := Bnc181.bnc04_rectangle_eq hu.ne' hv.ne hys hcs
    (by simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using (Subset.rfl : Q ⊆ Q))
    (fun p hp' => hr₀.trans_le (hp p (hQS (by
      simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hp'))))
    (fun p hp' => h.corner_positive p (hQK (by
      simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hp')) (by
        change p.1 ≠ p.2
        have hpm : p ∈ Q := by simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hp'
        linarith [hpm.1.2,hpm.2.1,h.eta_pos]))
    (fun v hv' => by
      have hv'' : v ∈ Icc (uS+η/2) (uS+η) := by simpa only [uIcc_of_le hv.le] using hv'
      have he := (hL v ⟨hv''.1,hv''.2.trans h.eta_right⟩).trans
        (h.corner_cone v ⟨by linarith [hv''.1,h.eta_pos],hv''.2⟩).symm
      have hΩ : 0 < Ω (uS,v) := h.corner_solution.2.2.2.2.2.1 _
        (hQK ⟨⟨hu.le,le_rfl⟩,hv''⟩)
      exact ⟨by rw [congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) he,Real.exp_log hΩ],
        congrArg Prod.fst he,congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) he⟩)
    (fun u hu' => by
      have hu'' : u ∈ Icc uA uS := by simpa only [uIcc_of_ge hu.le] using hu'
      have he := hB u hu''
      have hΩ : 0 < Ω (u,uS+η/2) := h.corner_solution.2.2.2.2.2.1 _
        (hQK ⟨hu'',le_rfl,hv.le⟩)
      exact ⟨by rw [congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) he,Real.exp_log hΩ],
        congrArg Prod.fst he,congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) he⟩)
  have hmem : ∀ p ∈ (Icc uA uS ×ˢ Icc (uS+η/2) X₂) ∩
      Geom.kM (uS-η) uS (uS+η), p ∈ uIcc uS uA ×ˢ uIcc (uS+η/2) (uS+η) := by
    intro p hp'
    simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using
      (show p ∈ Q from ⟨hp'.1.1,hp'.1.2.1,hp'.2.2.2.2⟩)
  exact ⟨fun p hp' => (H p (hmem p hp')).1,
    fun p hp' => (H p (hmem p hp')).2.1,fun p hp' => (H p (hmem p hp')).2.2⟩

end CriticalCollapse.Gcc258
