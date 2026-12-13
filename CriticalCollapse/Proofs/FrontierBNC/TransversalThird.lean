module

public import CriticalCollapse.Proofs.BnChainC.SourceXiPatch
public import CriticalCollapse.Proofs.BnChainC.Step4Assembly
public import CriticalCollapse.Proofs.BnChainC.CanonicalCompletion
public import CriticalCollapse.Proofs.FrontierORPH.BNC09

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Elem Bnc181 BnChainB BnChainC GGGou2

/-- The bounds for the first and third jets on a closed segment
control the second jet at its right endpoint. -/
private theorem second_jet_at_right {a b C A : ℝ} {y z w : ℝ → ℝ}
    (hab : a < b) (hA : 0 ≤ A)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (z t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (w t) (Icc a b) t)
    (hFirst : ∀ t ∈ Icc a b, |y t| ≤ C)
    (hThird : ∀ t ∈ Icc a b, |w t| ≤ A) :
    |z b| ≤ 2*C/(b-a)+A*(b-a) := by
  have hc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hd : ∀ t ∈ Ioo a b, HasDerivAt y (z t) t := by
    intro t ht
    exact (hy t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨t,ht,hSlope⟩ := exists_hasDerivAt_eq_slope y z hab hc hd
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hzt : |z t| ≤ 2*C/(b-a) := by
    rw [hSlope,abs_div,abs_of_pos (sub_pos.mpr hab)]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    exact (abs_sub _ _).trans (by linarith [hFirst _ (left_mem_Icc.mpr hab.le),hFirst _ hb])
  have hDist := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hz
    (fun t ht => by simpa only [Real.norm_eq_abs] using hThird t ht) (convex_Icc a b) ht' hb
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hDist
  calc
    _ ≤ |z b-z t|+|z t| := by simpa using abs_add_le (z b-z t) (z t)
    _ ≤ A*(b-t)+2*C/(b-a) := add_le_add hDist hzt
    _ ≤ _ := by nlinarith [mul_nonneg hA (sub_nonneg.mpr ht.1.le)]

/-- BNC-08#step-4. The near-centre jets of BNC-09 provide the
initial scalar and lapse derivatives. The two transports complete
the pure incoming third derivatives on the whole closed polygon. -/
theorem bnc08Step4
    {Λ a δ m C A L : ℝ} {J : Set ℝ} {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hLeft : ∀ ε ∈ J, a < uEps ε) (hWidth : ∀ ε ∈ J, uEps ε+δ ≤ X ε)
    (hSpan : ∀ ε ∈ J, X ε-a ≤ L) :
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let ω := fun ε p => Real.log (Ω ε p)
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ ε ∈ J, ∀ p ∈ D ε, m*(p.2-p.1) ≤ r ε p) →
    (∀ ε ∈ J, ∀ p ∈ D ε, |Ω ε p| ≤ C ∧
      ∀ f ∈ [r ε,φ ε,ω ε],
        |f p| ≤ C ∧ |partialU (D ε) f p| ≤ C ∧ |partialV (D ε) f p| ≤ C) →
    (∀ ε ∈ J, ∀ p ∈ D ε, δ ≤ p.2-p.1 →
      ∀ f ∈ [φ ε,ω ε], ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
        |((partialU (D ε))^[i] ((partialV (D ε))^[j] f)) p| ≤ C) →
    (∃ B > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      |((partialU (D ε))^[2] (r ε)) p| ≤ B ∧
      |((partialU (D ε))^[3] (r ε)) p| ≤ B ∧
      (δ < p.2-p.1 → |((partialU (D ε))^[2] (φ ε)) p| ≤ B) ∧
      |((partialU (D ε))^[2] (ω ε)) p| ≤ B) →
    (∀ ε ∈ J, ∀ p ∈ D ε, p.2-p.1 ≤ δ →
      |((partialU (D ε))^[2] (φ ε)) p| ≤ A ∧
      ∀ w : List Bool, w.length=3 →
        |wordPartial (D ε) w (φ ε) p| ≤ A ∧ |wordPartial (D ε) w (ω ε) p| ≤ A) →
    ∃ T > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      |((partialU (D ε))^[3] (φ ε)) p| ≤ T ∧ |((partialU (D ε))^[3] (ω ε)) p| ≤ T := by
  intro D ω hs hRad hFirst hAway hSteps hNear
  let N := max C (max A (2*C/(δ/2)+A*(δ/2)))
  have hCN : C ≤ N := le_max_left _ _
  have hAN : A ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hIN : 2*C/(δ/2)+A*(δ/2) ≤ N :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hAway' (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) (hpGap : δ/2 ≤ p.2-p.1)
      (f : ℝ × ℝ → ℝ) (hf : f ∈ [φ ε,ω ε]) (i : ℕ) (hi : i ≤ 1) (j : ℕ) (hij : i+j ≤ 3) :
      |((partialU (D ε))^[i] ((partialV (D ε))^[j] f)) p| ≤ N := by
    by_cases hGap : δ ≤ p.2-p.1
    · exact (hAway ε he p hp hGap f hf i hi j hij).trans hCN
    have hNearP : p.2-p.1 ≤ δ := (lt_of_not_ge hGap).le
    have hFirst' := (hFirst ε he p hp).2 f (List.mem_cons_of_mem _ hf)
    have hBounds (w : List Bool) (hw : w.length=3) (q : ℝ × ℝ) (hq : q ∈ D ε)
        (hNearQ : q.2-q.1 ≤ δ) : |wordPartial (D ε) w f q| ≤ A := by
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact ((hNear ε he q hq hNearQ).2 w hw).1
      · obtain rfl := List.mem_singleton.mp hf'
        exact ((hNear ε he q hq hNearQ).2 w hw).2
    have hsol := hs ε he
    have hfreg : ContDiffOn ℝ 3 f (D ε) := by
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact hsol.2.2.2.2.1
      · obtain rfl := List.mem_singleton.mp hf'
        exact hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
    have hMap : MapsTo (fun v : ℝ => (p.1,v)) (Icc (p.2-δ/2) p.2) (D ε) :=
      fun v hv => ⟨hp.1,hp.2.1,by linarith only [hv.1,hpGap],hv.2.trans hp.2.2.2⟩
    have hSecond (b : Bool) :
        |partialV (D ε) (Loc4b.pd (D ε) b f) p| ≤ N := by
      have hy : ContDiffOn ℝ 2 (Loc4b.pd (D ε) b f) (D ε) := by
        cases b
        · exact DoubleNull.contDiffOn_partialV (n := 2) hfreg hsol.2.1
        · exact DoubleNull.contDiffOn_partialU (n := 2) hfreg hsol.2.1
      have hz := DoubleNull.contDiffOn_partialV (n := 1) hy hsol.2.1
      have hb : p.2-δ/2 < p.2 := by linarith only [hδ]
      have hBound := second_jet_at_right hb hA
        (fun t ht => bnc08_vertical_derivative (hy.differentiableOn (by norm_num) _ (hMap ht)) hMap)
        (fun t ht => bnc08_vertical_derivative (hz.differentiableOn (by norm_num) _ (hMap ht)) hMap)
        (fun t ht => by
          have h := (hFirst ε he _ (hMap ht)).2 f (List.mem_cons_of_mem _ hf)
          cases b
          · exact h.2.2
          · exact h.2.1)
        (fun t ht => by
          have h := hBounds [false,false,b] rfl (p.1,t) (hMap ht)
            (by linarith only [hNearP,ht.2])
          cases b <;> exact h)
      rw [show p.2-(p.2-δ/2) = δ/2 by ring, Prod.mk.eta] at hBound
      exact hBound.trans hIN
    interval_cases i
    · have hj : j ≤ 3 := by omega
      interval_cases j
      · exact hFirst'.1.trans hCN
      · exact hFirst'.2.2.trans hCN
      · exact hSecond false
      · exact (hBounds [false,false,false] rfl p hp hNearP).trans hAN
    · have hj : j ≤ 2 := by omega
      interval_cases j
      · exact hFirst'.2.1.trans hCN
      · have hComm := Calc.partialV_partialU_comm hsol.2.1
          (Cext206.bn17_mem_closure_interior (hLeft ε he)
            (by linarith only [hWidth ε he,hδ])) (hfreg.of_le (by norm_num)) hp
        change |partialU (D ε) (partialV (D ε) f) p| ≤ N
        rw [← hComm]
        exact hSecond true
      · exact (hBounds [true,false,false] rfl p hp hNearP).trans hAN
  obtain ⟨Cxi,hCxi,hXi⟩ := bn05f_xi_rows_from_source hδ (hC.trans hCN) hA hLeft hWidth hs
    (fun ε he p hp => (hFirst ε he p hp).1.trans hCN)
    (fun ε he p hp f hf =>
      let h := (hFirst ε he p hp).2 f hf
      ⟨h.1.trans hCN,h.2.1.trans hCN,h.2.2.trans hCN⟩)
    hAway' (fun ε he p hp hoff => (hNear ε he p hp hoff).2)
  obtain ⟨B,hB,hSteps⟩ := hSteps
  let R := max Cxi (max B (max A (|Λ| *Cxi^2)))
  have hCxiR : Cxi ≤ R := le_max_left _ _
  have hBR : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hAR : A ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hVR : |Λ| *Cxi^2 ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR : 0 ≤ R := hCxi.le.trans hCxiR
  have hRight (ε : ℝ) (he : ε ∈ J) : uEps ε < X ε := by linarith [hWidth ε he]
  have hCl (ε : ℝ) (he : ε ∈ J) :=
    Cext206.bn17_mem_closure_interior (hLeft ε he) (hRight ε he)
  have r2 (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |partialU (D ε) (partialU (D ε) (partialV (D ε) (r ε))) p| ≤ |Λ| *Cxi^2 :=
    bnc08_radius_uuv_bound hCxi.le (hs ε he) hp
      (hXi ε he p hp (r ε) (by simp) 0 (by omega) 0 (by omega))
      (hXi ε he p hp (Ω ε) (by simp) 0 (by omega) 0 (by omega))
      (hXi ε he p hp (r ε) (by simp) 1 (by omega) 0 (by omega))
      (hXi ε he p hp (Ω ε) (by simp) 1 (by omega) 0 (by omega))
  have allR (ε : ℝ) (he : ε ∈ J) (w : List Bool) (hw : w.length ≤ 3) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |wordPartial (D ε) w (r ε) p| ≤ R := by
    have hh := bn05f_canonical_completion (hs ε he).2.1 (hCl ε he)
      ((hs ε he).2.2.2.1.of_le (by norm_num))
      (fun p hp => hXi ε he p hp (r ε) (by simp))
      (fun p hp => (hSteps ε he p hp).1) (r2 ε he) (fun p hp => (hSteps ε he p hp).2.1)
      w hw p hp
    exact hh.trans (max_le hCxiR (max_le hBR (max_le hVR hBR)))
  have allP (ε : ℝ) (he : ε ∈ J) (w : List Bool) (hw : w.length ≤ 2) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |wordPartial (D ε) w (φ ε) p| ≤ R := by
    have hP (p : ℝ × ℝ) (hp : p ∈ D ε) :
        |partialU (D ε) (partialU (D ε) (φ ε)) p| ≤ R := by
      by_cases hg : p.2-p.1 ≤ δ
      · exact ((hNear ε he p hp hg).1).trans hAR
      · exact ((hSteps ε he p hp).2.2.1 (lt_of_not_ge hg)).trans hBR
    exact (bn05f_second_completion (hs ε he).2.1 (hCl ε he) (hs ε he).2.2.2.2.1
      (fun p hp i hi j hj => hXi ε he p hp (φ ε) (by simp) i hi j (by omega))
      hP w hw p hp).trans (max_le hCxiR le_rfl)
  obtain ⟨T,hT,hTop⟩ := bnc08_step4_on_polygon hδ hm hR hA hLeft hRight hSpan hs hRad
    allR allP
    (fun ε he p hp i hi j hij => (hXi ε he p hp (φ ε) (by simp) i hi j hij).trans hCxiR)
    (fun ε he p hp => ⟨
      (hXi ε he p hp (Ω ε) (by simp) 0 (by omega) 0 (by omega)).trans hCxiR,
      (hXi ε he p hp (ω ε) (by simp [ω]) 1 (by omega) 0 (by omega)).trans hCxiR,
      (hSteps ε he p hp).2.2.2.trans hBR⟩)
    (fun ε he p hp hn =>
      ⟨((hNear ε he p hp hn).2 _ rfl).1,((hNear ε he p hp hn).2 _ rfl).1,
        ((hNear ε he p hp hn).2 _ rfl).2⟩)
  exact ⟨T,hT,fun ε he p hp => ⟨(hTop ε he p hp).1 [true,true,true] (by simp),
    (hTop ε he p hp).2⟩⟩

end CriticalCollapse.FrontierBNC
