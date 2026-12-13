module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.BackgroundSeamLeading
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerSeamEstimates

@[expose] public section

namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem Geom Gt36 NCData Rrx294

/-- Both fixed-seam comparison rows on the explicit terminal part
`|u|^η ≤ ε` of every prescribed lower development. -/
theorem exteriorFirstStrip_smallPowerSeam {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U VStar e C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < VStar ∧ 0 < e ∧ e ≤ 1/16 ∧ 0 < C ∧
    ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar, ∀ O r φ : ℝ × ℝ → ℝ,
      let DB := b0P n a V₀
      IsDoubleNullSolution 3 Λ DB O r φ →
      HasCenterData (b0D a) (phiCenterLog (b0c n)) (paperLapse n O)
        (r ∘ toUV n) (φ ∘ toUV n) →
      ∀ ε ∈ Ioo 0 (min e (eps1 a)),
      let c := b0c n
      let t := uEps ε
      let s := epsilonSeam c Λ ε
      let V := epsilonVSeam n c Λ ε
      let Q := kM a t s
      a < t → t < s → ∀ Oe re φe : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ Q Oe re φe → HasCenterData Q (phiCenterLog ((1-ε)*c)) Oe re φe →
      (∀ z ∈ Icc t s, 0 < partialV Q re (t,z)) →
      (∀ z ∈ Icc t s, re (t,z) = r (toUV n (t,z)) ∧ φe (t,z) = (1-ε)*φ (toUV n (t,z))) →
      ∀ u ∈ Icc a t, ∀ η : ℝ, |u|^η ≤ ε →
        |bondiGammabar Q re (u,s)-bondiGammabar DB r (u,V)| ≤ C*ε*|u|^(2-η) ∧
        |partialU Q φe (u,s)-(1-ε)*partialU DB φ (u,V)| ≤ C*ε*|u|^(1-b0alpha n-η) := by
  obtain ⟨UB,VStar,eB,B,hUB,hUB1,hV,heB,heB16,hB,bg⟩ := exteriorBackground_fixedSeamLeading hn hΛ
  obtain ⟨UL,hUL,eL,heL,_,L,hL,lower⟩ := regionIIEpsilonPart2_lowerSeamLeading hn hΛ
  let C := 2*L+B
  refine ⟨min UB UL,VStar,min eB eL,C,lt_min hUB hUL,(min_le_left _ _).trans hUB1,hV,
    lt_min heB heL,(min_le_left _ _).trans heB16,by dsimp [C]; positivity,?_⟩
  intro a ha V₀ hV₀ O r φ DB sol cen ε hε c t s V Q hat hts Oe re φe heSol heCen hslope htr u hu η hbranch
  have hεB : ε ∈ Ioo 0 (min eB (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have hεL : ε ∈ Ioo 0 (min eL (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (min_le_right _ _) le_rfl)⟩
  obtain ⟨gB,nB⟩ := bg a ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩ V₀ hV₀ O r φ sol cen ε hεB u hu
  obtain ⟨_,gL,nL⟩ := lower a ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩ V₀ hV₀.1 O r φ sol cen ε hεL
    hat hts Oe re φe heSol heCen hslope htr u hu
  let x := |u|
  have hu0 := hu.2.trans_lt (uEps_neg hε.1)
  have hx : 0 < x := abs_pos.mpr hu0.ne
  have hx1 : x ≤ 1 := by dsimp [x]; rw [abs_of_neg hu0]; linarith only [ha.1,hu.1,min_le_left UB UL,hUB1]
  have hε16 := (hεB.2.le.trans (min_le_left _ _)).trans heB16
  have hfactor : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1-ε)]; linarith only [hε.1]
  have ce2 : ((1-ε)*c)^2 ≤ c^2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    nlinarith only [mul_nonneg hε.1.le (show 0 ≤ 2-ε by linarith only [hε16])]
  have halpha : alphaC (cEps c ε) ≤ b0alpha n :=
    mul_le_mul ce2 (add_le_add ce2 (le_refl 1)) (by positivity) (sq_nonneg _)
  have hsPow := Real.rpow_le_rpow_of_exponent_ge hx hx1 (sub_le_sub_left halpha 1)
  have absorb (k : ℝ) : x^k ≤ ε*x^(k-η) := by
    calc
      _ = x^η*x^(k-η) := by rw [← Real.rpow_add hx]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbranch (by positivity)
  have absorbC (k : ℝ) := mul_le_mul_of_nonneg_left (absorb k) (show 0 ≤ C by dsimp [C]; positivity)
  have gabs : |bondiGammabar Q re (u,s)-1| ≤ 2*(L*x^2) := by
    rw [bondiGammabar,show -2*partialU Q re (u,s)-1 = -2*(partialU Q re (u,s)+1/2) by ring,abs_mul,
      show |(-2:ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left gL (by norm_num)
  constructor
  · calc
      _ ≤ _ := abs_sub_le _ 1 _
      _ ≤ 2*(L*x^2)+B*x^2 := add_le_add gabs (by rwa [abs_sub_comm])
      _ = C*x^(2:ℝ) := by dsimp [C]; norm_num; ring
      _ ≤ _ := by simpa only [mul_assoc] using absorbC 2
  · let nb := partialU DB φ (u,V)
    have ns : |(1-ε)*(c/x-nb)| ≤ B*x^(1-b0alpha n) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hfactor).trans (by rwa [abs_sub_comm])
    calc
      _ = |(partialU Q φe (u,s)-cEps c ε/x)+(1-ε)*(c/x-nb)| := by congr 1; dsimp [cEps,nb]; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ L*x^(1-b0alpha n)+B*x^(1-b0alpha n) :=
        add_le_add (nL.trans (mul_le_mul_of_nonneg_left hsPow hL.le)) ns
      _ ≤ C*x^(1-b0alpha n) := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using absorbC (1-b0alpha n)

end CriticalCollapse.Cond
