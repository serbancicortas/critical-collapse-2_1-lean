module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BackgroundVariation
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerSeamEstimates
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SeamTransport
import CriticalCollapse.Proofs.MiscBGB.SourceSeam

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Gt36 NCData Geom Rrx294 RrChainC

private theorem pairedSeamBound {f₂ f₁ g₂ g₁ lead s A B C x ε η p : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x) (hsmall : x^η ≤ ε)
    (hs : |s| ≤ 1) (hf₂ : |f₂-lead| ≤ A*x^p) (hf₁ : |f₁-lead| ≤ A*x^p)
    (hg : |g₂-g₁| ≤ B*x^p) (hmatch : |f₁-s*g₁| ≤ C*ε*x^(p-η)) :
    |f₂-s*g₂| ≤ (C+2*A+B)*ε*x^(p-η) := by
  have hdiff : |f₂-f₁| ≤ 2*A*x^p := by
    have h := abs_sub_le f₂ lead f₁
    rw [abs_sub_comm lead f₁] at h
    linarith
  have hscaled : |s*(g₂-g₁)| ≤ B*x^p := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hg
  have hpow : x^p ≤ ε*x^(p-η) := by
    calc
      _ = x^η*x^(p-η) := by rw [← Real.rpow_add hx]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hx.le _)
  calc
    _ = |((f₁-s*g₁)+(f₂-f₁))-s*(g₂-g₁)| := by congr 1; ring
    _ ≤ (|f₁-s*g₁|+|f₂-f₁|)+|s*(g₂-g₁)| := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (C*ε*x^(p-η)+2*A*x^p)+B*x^p := add_le_add (add_le_add hmatch hdiff) hscaled
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hpow hA,mul_le_mul_of_nonneg_left hpow hB]

/-- The two native order-zero seam premises of L.2732, with the stated
uniform weights, at the terminal corner and whenever |u|^η ≤ ε.
The initial comparison on the moving curve comes from RR-63-D. -/
theorem regionIIEpsilonPart2_smallSeamIncoming {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    let c := b0c n
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ob rb φb,
    let P := b0P n uIn V₀
    let D := b0D uIn
    let r := rb ∘ toUV n
    let φ := φb ∘ toUV n
    IsDoubleNullSolution 3 Λ P Ob rb φb →
    (∀ p ∈ P, 0 < partialV P rb p) →
    HasCenterData D (phiCenterLog c) (paperLapse n Ob) r φ →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
    let t := uEps ε
    let s := epsilonSeam c Λ ε
    let Q := kM uIn t s
    ∀ Oe re φe, IsDoubleNullSolution 3 Λ Q Oe re φe →
    HasCenterData Q (phiCenterLog (cEps c ε)) Oe re φe →
    (∀ v ∈ Icc t s, 0 < partialV Q re (t,v)) →
    (∀ v ∈ Icc t s, re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
    ∀ u ∈ Icc uIn t, u = t ∨ |u|^η ≤ ε →
      |bondiGammabar Q re (u,s) - bondiGammabar D r (u,s)| ≤ C*ε*|u|^(2-η) ∧
      |partialU Q φe (u,s) - (1-ε)*partialU D φ (u,s)| ≤ C*ε*|u|^(1-alphaC c-η) := by
  intro c
  obtain ⟨UL,hUL,eL,heL,he16,A,hA,leading⟩ := regionIIEpsilonPart2_lowerStripLeading hn hΛ
  obtain ⟨UB,hUB,eB,heB,B,hB,background⟩ := regionIIEpsilonPart2_backgroundIncomingVariation hn hΛ
  obtain ⟨UM,hUM,eM,heM,M,hM,transport⟩ := regionIIEpsilonPart2_seamTransport hn hΛ hη
  obtain ⟨UG,hUG,geo⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min (min UL UB) (min UM UG)
  let e := min eL (min eB eM)
  let C := M+4*A+B
  have hMC : M ≤ C := by dsimp [C]; linarith
  refine ⟨U,lt_min (lt_min hUL hUB) (lt_min hUM hUG.1),e,lt_min heL (lt_min heB heM),
    C,hM.trans_le hMC,?_⟩
  intro uIn hu V₀ hV Ob rb φb P D r φ hs hPos hBC ε he t s Q Oe re φe hQ hCe hVQ hTr u hi branch
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {z : ℝ} (h : e ≤ z) : ε ∈ Ioo 0 (min z (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have hel := cut (z := eL) (min_le_left _ _)
  have he₁₆ := (hel.2.trans_le (min_le_left _ _)).trans_le he16
  have hepos := he.1
  have hε1 : ε ≤ 1 := by linarith only [he₁₆]
  have huG := cone (Z := UG) (by simp [U,min_le_iff])
  obtain ⟨hut,wider,_⟩ := geo c (b0c_sq_eq n hn) uIn huG ε
    ⟨he.1,lt_min he₁₆ (he.2.trans_le (min_le_right _ _))⟩
  have hts : t < s := wider t ⟨hut.le,le_rfl⟩
  have ht : t < 0 := uEps_neg he.1
  have hu0 := hi.2.trans_lt ht
  let x := |u|
  let a := vCurveEps c Λ ε u
  have hx : 0 < x := abs_pos.mpr hu0.ne
  have hx1 : x ≤ 1 := by dsimp [x]; rw [abs_of_neg hu0]; linarith only [hi.1,huG.1,hUG.2]
  have hce : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [he₁₆]) (b0Par_c_pos n hn).ne'
  have has : a ≤ s := MiscBGB.epsilon_curve_monotone hΛ hce hu0 ht hi.2
  have hs0 : s < 0 := vCurveEps_neg c Λ ε _ hΛ hce ht
  have H := transport uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb φb hs hBC ε
    (cut (by simp [e,min_le_iff])) Oe re φe hQ hCe hTr u hi a ⟨le_rfl,has⟩
  simp only [show vCurveEps (b0c n) Λ ε u = a from rfl,intervalIntegral.integral_same,
    mul_zero,sub_zero] at H
  have matchG : |bondiGammabar Q re (u,a)-bondiGammabar D r (u,a)| ≤ M*ε*x^(2-η) := H.1
  have matchN : |partialU Q φe (u,a)-(1-ε)*partialU D φ (u,a)| ≤ M*ε*x^(1-alphaC c-η) := H.2
  have grow {w z K : ℝ} (h : z ≤ K*ε*x^w) (hle : K ≤ C) :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hepos.le) (Real.rpow_nonneg hx.le w))
  rcases branch with ht' | hsmall
  · have ha : a = s := by dsimp only [a]; rw [ht']; rfl
    exact ⟨ha ▸ grow matchG hMC,ha ▸ grow matchN hMC⟩
  have ⟨bgG,bgN⟩ := background uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb φb hs hPos hBC ε
    (cut (by simp [e,min_le_iff])) u hi
  have H₁ := leading uIn (cone (by simp [U,min_le_iff])) V₀ hV Ob rb φb hs hBC ε
    hel hut hts Oe re φe hQ hCe hVQ hTr
  have hFirst (v : ℝ) (hv : v ∈ Icc a s) : (u,v) ∈ firstStrip c Λ uIn ε :=
    ⟨⟨hi.1,hi.2,hv.1,hv.2.trans hs0.le⟩,hv.2⟩
  have hα := rrP_parameterShifts (b0Par_c_sq_mem n hn).1.1 (b0Par_c_sq_mem n hn).1.2 hepos.le he₁₆.le
  have hd : (cEps c ε)^2 ≤ c^2 := hα.2.2.2.2.1
  have hαd : alphaC (cEps c ε) ≤ alphaC c := by
    unfold alphaC
    gcongr
  have hbound v (hv : v ∈ Icc a s) :
      |bondiGammabar Q re (u,v)-1| ≤ (2*A)*x^(2:ℝ) ∧
      |partialU Q φe (u,v)-cEps c ε/x| ≤ A*x^(1-alphaC c) := by
    obtain ⟨_,hr,hφ⟩ := H₁ (u,v) (hFirst v hv)
    constructor
    · change |(-2)*partialU Q re (u,v)-1| ≤ _
      rw [show (-2)*partialU Q re (u,v)-1 = (-2)*(partialU Q re (u,v)+1/2) by ring,
        abs_mul,abs_neg,abs_of_pos two_pos,Real.rpow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left hr zero_le_two
    · exact hφ.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1
        (sub_le_sub_left hαd 1)) hA.le)
  obtain ⟨sg,sn⟩ := hbound s ⟨has,le_rfl⟩
  obtain ⟨ag,an⟩ := hbound a ⟨le_rfl,has⟩
  constructor
  · rw [← Real.rpow_two] at bgG
    have G := pairedSeamBound (p := 2) (s := 1) (by positivity) hB.le hx hsmall
      (by norm_num) sg ag bgG (by simpa only [one_mul] using matchG)
    simp only [one_mul] at G
    exact grow G (by dsimp [C]; linarith)
  · exact grow (pairedSeamBound hA.le hB.le hx hsmall (abs_le.mpr ⟨by linarith,by linarith⟩)
      sn an bgN matchN) (by dsimp [C]; linarith)

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_smallSeamIncoming
