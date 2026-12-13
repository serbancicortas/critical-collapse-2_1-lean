module

public import CriticalCollapse.Proofs.Prio10.StandingFirstStripBackground
public import CriticalCollapse.Proofs.CondRIIE1_BD.Geometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Gt36 MiscBGB NCData Rrx294

private theorem seam_lapse_upper {x a y A G : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hA : 0 ≤ A)
    (h : G ≤ A * x^a / (x^(a+2) + y)) : G ≤ A * x^(-2 : ℝ) := by
  have hX := Real.rpow_pos_of_pos hx (a+2)
  calc
    G ≤ A * x^a / (x^(a+2) + y) := h
    _ ≤ A * x^a / x^(a+2) := div_le_div_of_nonneg_left (by positivity) hX (by linarith only [hy])
    _ = A * x^(-2 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub hx]
      congr 2
      ring

/-- Bound the lapse and the first radial barred-lapse field using the radial identity.
On the branch of the seam where |u|^η ≤ ε the zeroth lapse comparison
already follows from Step 4 and the standing IIF-BG bound. The estimate
has no width remainder (arXiv v1 L.2675, 2732, 2757–2758). -/
theorem regionIIEpsilonPart2_smallSeamLapseRadius {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (A Ar : ℝ) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
    let DB := b0P n uIn V₀
    IsDoubleNullSolution 3 Λ DB Ω r φ →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n) →
    (∀ p ∈ DB, 0 < partialV DB r p) →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
    let c := b0c n
    let V := b0Vchart n (epsilonSeam c Λ ε)
    ∀ u ∈ Icc uIn (uEps ε), ∀ η : ℝ, |u|^η ≤ ε →
    ∀ G W : ℝ, 0 ≤ G → G ≤ A*(|u|^(c^2)/(|u|^(c^2+2)+|W|^(2*(n:ℝ)-1))) →
      |G - bondiGamma DB Ω r (u,V)| ≤ C * ε * |u|^(-2-η) ∧
      (∀ R : ℝ, |R| ≤ Ar*|u| →
        |(-Λ)*G*R - (-Λ)*bondiGamma DB Ω r (u,V)*r (u,V)| ≤ C*ε*|u|^(-1-η)) := by
  obtain ⟨UB,hUB,_,e,he,he16,B,hB,bg⟩ := Prio10.bd_firstStrip_standing_background hn hΛ
  obtain ⟨_,_,_,_,UG,hUG,hUGhalf,geo⟩ := BondiDifference.strip_geometry n hn Λ hΛ
  let U := min UB UG
  let C := max (A+B) (|Λ| *(A*Ar+B))
  have hCs : A+B ≤ C := le_max_left _ _
  have hCr : |Λ| *(A*Ar+B) ≤ C := le_max_right _ _
  refine ⟨U,lt_min hUB hUG,e,he,C,(by linarith only [hA,hB] : 0 < A+B).trans_le hCs,?_⟩
  intro uIn hu V₀ hV Ω r φ DB hSol hCenter hPos ε hε c V u hu' η hsmall G W hG hGW
  have huB : uIn ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have h16 := (hε.2.trans_le (min_le_left _ _)).trans_le he16
  have h1 := hε.2.trans_le (min_le_right _ _)
  have ht := uEps_neg hε.1
  have hut := ((bn01_between_iff hu.2 (by linarith only [huG.1,hUGhalf]) hε.1).2 h1).1
  have hce : cEps c ε ≠ 0 := (mul_pos (by linarith only [h16]) (b0Par_c_pos n hn)).ne'
  let S := firstStripCommonDomain n c Λ ε uIn
  let p := (u,V)
  have hpF := RrChainC.strip2Z0_incomingInFirstStrip hΛ hce hε.1 hu'
  have hp : p ∈ S := ⟨(u,epsilonSeam c Λ ε),⟨hu',hpF.1.2.2.1,le_rfl⟩,rfl⟩
  have hsub := (geo uIn huG ε ⟨hε.1,lt_min h16 h1⟩).1
  have hSD : S ⊆ DB := by
    rintro _ ⟨q,hq,rfl⟩
    have hnq := vCurveEps_neg c Λ ε (uEps ε) hΛ hce ht
    have hF : q ∈ RrChainC.firstStrip c Λ uIn ε :=
      ⟨⟨hq.1.1,hq.1.2,hq.2.1,(hq.2.2.trans_lt hnq).le⟩,hq.2.2⟩
    have hIm : toUV n q ∈ toUV n '' b0D uIn := ⟨q,hsub hF,rfl⟩
    rw [toUV_image_b0D (by omega : 1 ≤ n)] at hIm
    exact ⟨hIm.1,hIm.2.1,hIm.2.2.1,hIm.2.2.2.le.trans hV.le⟩
  have hU := (firstStripCommonDomain_geometry hn (b0Par_c_sq n hn) hΛ hε.1 h16.le hut).1
  have hrv := Model2.partialV_subset hSD hU hp (hSol.2.2.2.1.differentiableOn (by norm_num) p (hSD hp))
  have row := ((bg uIn huB V₀ hV hSol hCenter ε hε.1 (hε.2.le.trans (min_le_left _ _)) h1).1 p hp)
  have hbg := row.2.2.2.2.2.2.1
  change bondiGamma S Ω r p ≤ B*|u|^(c^2)/(|u|^(c^2+2)+|V|^(2*(n:ℝ)-1)) at hbg
  have hEq : bondiGamma S Ω r p = bondiGamma DB Ω r p := by unfold bondiGamma; rw [hrv]
  rw [hEq] at hbg
  have hpos : 0 < bondiGamma DB Ω r p := div_pos (hSol.2.2.2.2.2.1 p (hSD hp)) (hPos p (hSD hp))
  have hx := abs_pos.mpr (hu'.2.trans_lt ht).ne
  have h₂ := seam_lapse_upper (a := c^2) hx (Real.rpow_nonneg (abs_nonneg W) (2*(n:ℝ)-1)) hA
    (by rwa [mul_div_assoc] : G ≤ A*|u|^(c^2)/(|u|^(c^2+2)+|W|^(2*(n:ℝ)-1)))
  have h₀ := seam_lapse_upper hx (Real.rpow_nonneg (abs_nonneg V) _) hB.le hbg
  have hsum := abs_sub_le G 0 (bondiGamma DB Ω r p)
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg hG,abs_of_pos hpos] at hsum
  have grow (b K L : ℝ) (h : b ≤ K*|u|^L) (hK : K ≤ C) :
      b ≤ C*ε*|u|^(L-η) := by
    have hpow : |u|^L ≤ ε * |u|^(L-η) := by
      calc
        _ = |u|^η * |u|^(L-η) := by rw [← Real.rpow_add hx]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (abs_nonneg _) _)
    exact h.trans ((mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hx.le _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow ((add_nonneg hA hB.le).trans hCs)))
  constructor
  · apply grow _ (A+B) (-2) _ hCs
    exact hsum.trans (by rw [add_mul]; exact add_le_add h₂ h₀)
  · intro R hR
    have hr : |r p| ≤ |u| := by
      have hrlo : |u|/3 ≤ r p := row.1
      rw [abs_of_nonneg ((by positivity : 0 ≤ |u|/3).trans hrlo)]
      exact row.2.1
    have product (g R' a b : ℝ) (ha : 0 ≤ a) (hg : |g| ≤ a*|u|^(-2:ℝ))
        (hr' : |R'| ≤ b*|u|) : |(-Λ)*g*R'| ≤ |Λ| *(a*b)*|u|^(-1:ℝ) := by
      simp only [abs_mul,abs_neg]
      have hpow : |u|^(-2:ℝ)*|u| = |u|^(-1:ℝ) := by
        rw [← Real.rpow_add_one hx.ne']; norm_num
      calc
        _ ≤ (|Λ| *(a*|u|^(-2:ℝ)))*(b*|u|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg (abs_nonneg _)) hr'
            (abs_nonneg _) (by positivity)
        _ = _ := by rw [← hpow]; ring
    have he' := product G R A Ar hA (by rwa [abs_of_nonneg hG]) hR
    have hb' := product _ _ B 1 hB.le (by rwa [abs_of_pos hpos]) (by simpa only [one_mul] using hr)
    apply grow _ _ (-1) _ hCr
    exact (abs_sub _ _).trans ((add_le_add he' hb').trans (by ring_nf; exact le_rfl))

/-- On the branch of the seam where |u|^η ≤ ε the zeroth lapse comparison
already follows from Step 4 and the standing IIF-BG bound. The estimate
has no width remainder (arXiv v1 L.2675, 2732, 2757–2758). -/
theorem regionIIEpsilonPart2_smallSeamLapse {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
    let DB := b0P n uIn V₀
    IsDoubleNullSolution 3 Λ DB Ω r φ →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n) →
    (∀ p ∈ DB, 0 < partialV DB r p) →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
    let c := b0c n
    let V := b0Vchart n (epsilonSeam c Λ ε)
    ∀ u ∈ Icc uIn (uEps ε), ∀ η : ℝ, |u|^η ≤ ε →
    ∀ G W : ℝ, 0 ≤ G → G ≤ A*(|u|^(c^2)/(|u|^(c^2+2)+|W|^(2*(n:ℝ)-1))) →
      |G - bondiGamma DB Ω r (u,V)| ≤ C * ε * |u|^(-2-η) := by
  obtain ⟨U,hU,e,he,C,hC,run⟩ := regionIIEpsilonPart2_smallSeamLapseRadius hn hΛ A 0 hA
  refine ⟨U,hU,e,he,C,hC,?_⟩
  intro uIn hu V₀ hV Ω r φ DB hSol hCenter hPos ε hε c V u hu' η hsmall G W hG hGW
  exact (run uIn hu V₀ hV Ω r φ hSol hCenter hPos ε hε u hu' η hsmall G W hG hGW).1

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_smallSeamLapse
