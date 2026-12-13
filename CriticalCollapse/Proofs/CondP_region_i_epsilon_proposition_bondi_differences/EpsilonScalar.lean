module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ScalarNullWeights
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.MetricWeights
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.RegionClosure
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ChartGeometry
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.WeightedSource

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem B0 B0x287 GammaCe Ri211 DoubleNull
open scoped Function

/-- Uniform radial and scalar one-null weights on the actual epsilon
chart, including the scalar initial cone. -/
theorem epsilon_scalar_radial_weights_of_skel
    (hExist : Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∃ C_in > 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let a := uEps ε
      let D := regionIEps uIn a c Λ ε
      ∀ S : NonCollapsingSolutionData a (vCurveEps c Λ ε a) ε Λ,
      S.domainEps = D →
      HasCenterData D (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps →
      (∀ v, (a, v) ∈ D →
        S.radius (a, v) = rb (toUV n (a, v)) ∧ S.phi (a, v) = φb (toUV n (a, v))) →
      let chart := Gt36.bondiMap S.radiusEps
      let inv := Function.invFunOn chart D
      let B := chart '' D
      let f := S.phiEps ∘ inv
      let g := Model2.renormLapse D S.OmegaEpsSq S.radiusEps ∘ inv
      let h := Gt36.bondiGammabar D S.radiusEps ∘ inv
      let N := fun q => BondiConv2.bondiN B (h q) f q
      (∀ p ∈ D, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |((partialV B)^[k] f) (chart p)| ≤
          C/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^(k-1)) ∧
        |((partialV B)^[k] g) (chart p)| ≤ C*|p.1/p.2|^((cEps c ε)^2)/|p.2|^k ∧
        |((partialV B)^[k] h) (chart p)| ≤ C*|p.1/p.2|^((cEps c ε)^2)*|p.1|/|p.2|^(k-1)) ∧
      (∀ p ∈ D,
        |N (chart p)| ≤ C/|p.1| ∧
        |partialV B N (chart p)| ≤ C/|p.1|^2*|p.1/p.2|^(1/2:ℝ) ∧
        |((partialV B)^[2] N) (chart p)| ≤ C/|p.1|^3*|p.1/p.2|^(3/2:ℝ)) ∧
      (∀ p ∈ D,
        |Model2.renormLapse D S.OmegaEpsSq S.radiusEps (inv (chart p))| ≤
          C * |p.1/p.2|^((cEps c ε)^2) ∧
        |Gt36.bondiGammabar D S.radiusEps (inv (chart p))| ≤ C) ∧
      ∀ ρ : ℝ, (uIn, ρ) ∈ B → ∀ k : ℕ, k ≤ 3 →
        |((partialV B)^[k] f) (uIn, ρ)| ≤ C_in := by
  obtain ⟨Us, hUs, hUs1, HS⟩ := epsilonRegion_subset_original hn hΛ
  obtain ⟨Ur, hUr, er, her, hcap, M₀, hM₀, HR⟩ :=
    epsilon_radial_source_rows_of_skel hExist n hn Λ hΛ
  let U := min Us Ur
  let e := min (1/16 : ℝ) er
  let K := curveCoeffEps (b0c n) Λ 0
  let M := 1+M₀
  let A := K^(-(b0c n)^2)
  let R := M^2*A
  let Cᵣ := (64+1024*R+3072*R^2)*(1+M^3*A)
  let Bmetric := Cᵣ+M
  let J := 1+(4+4*M)*Bmetric^2
  let T := Bmetric*(J+3*J^2+J^3)
  let Cmetric := T+|Λ| * (Bmetric+2*T)*(1+M)
  let Cnull := (16+64*R)*(1+M^2*A)
  let C := Cᵣ + M + 2 + Cmetric + Cnull
  have hK : 0 < K := by
    unfold K curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hA : 0 ≤ A := Real.rpow_nonneg hK.le _
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hM₀]
  have hM₀M : M₀ ≤ M := by dsimp [M]; linarith only
  have hCr : 0 < Cᵣ := by dsimp only [Cᵣ,R]; positivity
  have hBmetric : 0 < Bmetric := by dsimp only [Bmetric]; positivity
  have hCmetric : 0 ≤ Cmetric := by dsimp only [Cmetric,T,J]; positivity
  have hCnull : 0 ≤ Cnull := by dsimp only [Cnull,R]; positivity
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hBase : 0 ≤ Cᵣ+M+2 := by positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by positivity : 0 < Cᵣ+M+2) hCmetric) hCnull
  have hCrC : Cᵣ ≤ C :=
    (((le_add_of_nonneg_right hMpos.le : Cᵣ ≤ Cᵣ+M).trans
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))).trans
      (le_add_of_nonneg_right hCmetric)).trans (le_add_of_nonneg_right hCnull)
  have hMetricC : Cmetric ≤ C :=
    (le_add_of_nonneg_left hBase).trans (le_add_of_nonneg_right hCnull)
  have hNullC : Cnull ≤ C := le_add_of_nonneg_left (add_nonneg hBase hCmetric)
  refine ⟨U, lt_min hUs hUr, e, lt_min (by norm_num) her, (min_le_right _ _).trans hcap,
    C, hC, ?_⟩
  intro uIn hu
  let m := min 1 (K*|uIn|^((b0c n)^2+2))
  let F := C / (Real.sqrt |uIn| * Real.sqrt m * m^2)
  let Cin := F + |Real.log (|uIn|)| + F*|uIn|
  have hm : 0 < m := lt_min one_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hF : 0 < F := by dsimp only [F]; positivity [hu.2.ne, hm]
  refine ⟨Cin, by dsimp only [Cin]; positivity, ?_⟩
  intro V₀ hV₀ Ωb rb φb hsol hc ε hε c a D S hEq hcE hMatch chart inv B f g h N
  have he16 : ε ∈ Ioo (0 : ℝ) (1/16) :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεr : ε ∈ Ioo (0 : ℝ) (min er (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min (min_le_right _ _) le_rfl)⟩
  have hUS : uIn ∈ Ico (-Us) 0 :=
    ⟨(neg_le_neg (min_le_left Us Ur)).trans hu.1,hu.2⟩
  have hUR : uIn ∈ Ico (-Ur) 0 :=
    ⟨(neg_le_neg (min_le_right Us Ur)).trans hu.1,hu.2⟩
  have hsub : D ⊆ regionK (c^2) K uIn := HS uIn hUS ε he16
  have hDomain : D ⊆ GarfExact.D0 := by
    intro q hq
    have h := hsub hq
    exact ⟨h.2.2.1, h.2.2.2.trans_lt
      (neg_lt_zero.mpr (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr h.2.1.ne) _)))⟩
  have hs : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps := hEq ▸ S.solutionEps
  have H := HR uIn hUR V₀ hV₀ Ωb rb φb hsol hc ε hεr S hEq hcE hMatch
  obtain ⟨hCompact, hSlices⟩ := epsilonRegion_compact_slices uIn a c Λ ε
  let ce := cEps c ε
  have hce : |ce| ≤ 1 := by
    have hpow : ce^2 ≤ c^2 := by
      unfold ce cEps
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [he16.1, he16.2])
    have hh := (b0Par_c_sq_mem n hn).1.2
    nlinarith only [hpow, hh, sq_abs ce, abs_nonneg ce]
  have hvLower : ∀ p ∈ D, 1/4 ≤ partialV D S.radiusEps p := fun p hp => (H p hp).1.1
  have hPos : ∀ p ∈ D, 0 < partialV D S.radiusEps p := fun p hp => by linarith only [hvLower p hp]
  have hRadius : ContDiffOn ℝ 3 S.radiusEps D := hs.2.2.2.1.of_le (by norm_num)
  have hChart := Gt36.gt36_compact_chart hs.2.1 hCompact hSlices hRadius hPos
  have hIn : uIn < a := ((bn01_between_iff hu.2 (by linarith only [hUS.1,hUs1]) he16.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  have hce₀ : ce ≠ 0 :=
    mul_ne_zero (by linarith only [he16.2])
      (sq_pos_iff.mp (lt_of_lt_of_le (by norm_num) (b0Par_c_sq_mem n hn).1.1))
  have hClosure : D ⊆ closure (interior D) :=
    (epsilonRegion_denseInterior hIn (uEps_neg he16.1) hΛ hce₀ S.hab).2
  obtain ⟨hB,hG,hF₃,eg,eh⟩ := bondi_metric_first_equations hs hClosure
    hChart.1.injOn hChart.2.2.2.2 hvLower
  have hNullEq := (bondi_oneN_on_compactImage hs.2.1 hCompact hSlices hRadius hs.2.2.2.2.1 hPos).2
  have hPoint (p : ℝ × ℝ) (hp : p ∈ D) :
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |((partialV B)^[k] f) (chart p)| ≤ C/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^(k-1)) ∧
        |((partialV B)^[k] g) (chart p)| ≤ C*|p.1/p.2|^(ce^2)/|p.2|^k ∧
        |((partialV B)^[k] h) (chart p)| ≤ C*|p.1/p.2|^(ce^2)*|p.1|/|p.2|^(k-1)) ∧
      (|N (chart p)| ≤ C/|p.1| ∧
        |partialV B N (chart p)| ≤ C/|p.1|^2*|p.1/p.2|^(1/2:ℝ) ∧
        |((partialV B)^[2] N) (chart p)| ≤ C/|p.1|^3*|p.1/p.2|^(3/2:ℝ)) := by
    obtain ⟨_, _, hrU, hΓ, hR2, hR3, hV1, hV2, hV3, hU, hUV, hUVV⟩ := H p hp
    have hpG := hDomain hp
    have hV := abs_pos.mpr hpG.2.ne
    have hX : 1 ≤ |p.1/p.2| := by
      rw [abs_div, one_le_div hV, abs_of_neg hpG.2, abs_of_neg (hpG.1.trans_lt hpG.2)]
      exact neg_le_neg hpG.1
    have hpow : (cEps c ε)^2 ≤ c^2 := by
      unfold cEps
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [he16.1, he16.2])
    have hcut : |p.1| ≤ 1 := by
      have hgu := (hsub hp).1
      rw [abs_of_neg (hpG.1.trans_lt hpG.2)]
      linarith only [hUS.1, hgu, hUs1]
    have hexp : 0 ≤ 2 - c^2*(c^2+1) := by
      have h := (b0Par_c_sq_mem n hn).1.2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.le)
        (show 0 ≤ c^2+2 by positivity)]
    have hScale : |p.1|^2 * |p.1/p.2|^((cEps c ε)^2) ≤ A := calc
      _ ≤ |p.1|^2 * |p.1/p.2|^(c^2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hpow) (sq_nonneg _)
      _ ≤ epsilonK (c^2) K p.1 := by
        simpa only [abs_div] using riaEs_region_weight (sq_nonneg c) hK (hsub hp)
      _ ≤ A := by
        unfold epsilonK A
        exact mul_le_of_le_one_right (Real.rpow_nonneg hK.le _)
          (Real.rpow_le_one (abs_nonneg _) hcut hexp)
    have grow {z w : ℝ} (h : |z| ≤ M₀*w) : |z| ≤ M*w := by
      have hw : 0 ≤ w := by
        by_contra! hh
        exact (not_lt_of_ge (abs_nonneg z)) (h.trans_lt (mul_neg_of_pos_of_neg hM₀ hh))
      exact h.trans (mul_le_mul_of_nonneg_right hM₀M hw)
    have hrM : S.radiusEps p ≤ M*|p.1| := by
      calc
        _ ≤ M₀*(|p.1|-|p.2|) := hrU
        _ ≤ M₀*|p.1| := mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) hM₀.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hM₀M (abs_nonneg _)
    have hr₀ := (hcE.1 p hp).1
    have Hrad := scalar_bondi_radial_weights hs.2.1 hCompact hSlices hRadius
      hs.2.2.2.2.1 hvLower hDomain hp hce hM hA hr₀ hrM hScale
      (grow hR2) (grow hR3) (grow hV1) (grow hV2) (grow hV3)
    have hu := abs_pos.mpr (hpG.1.trans_lt hpG.2).ne
    have hvu' : |p.2| ≤ |p.1| := by
      rw [abs_of_neg hpG.2, abs_of_neg (hpG.1.trans_lt hpG.2)]
      exact neg_le_neg hpG.1
    have hgval : |g (chart p)| ≤ Bmetric*|p.1/p.2|^(ce^2) := by
      change |Model2.renormLapse D S.OmegaEpsSq S.radiusEps (inv (chart p))| ≤ _
      rw [show inv (chart p) = p from hChart.1.injOn.leftInvOn_invFunOn hp]
      exact hΓ.trans (mul_le_mul_of_nonneg_right
        (hM₀M.trans (le_add_of_nonneg_left hCr.le)) (Real.rpow_nonneg (abs_nonneg _) _))
    have hrad' (k : ℕ) (h₁ : 1 ≤ k) (h₃ : k ≤ 3) :
        |((partialV B)^[k] f) (chart p)| ≤ Bmetric/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^(k-1)) :=
      (Hrad k h₁ h₃).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (by linarith only [hM])) (by positivity))
    have HH := bondi_radial_metric_weights hBmetric (by linarith only [hM] : 0 ≤ M)
      hB hG hF₃ eg eh (mem_image_of_mem chart hp) hu hV hvu'
      (Real.rpow_nonneg (abs_nonneg _) _) hr₀ hrM hgval hrad'
    refine ⟨?_,?_⟩
    · intro k hk₁ hk₃
      obtain ⟨hgk,hbk⟩ := HH k hk₁ hk₃
      have hKg : |((partialV B)^[k] g) (chart p)| ≤ Cmetric*|p.1/p.2|^(ce^2)/|p.2|^k := hgk
      have hKh : |((partialV B)^[k] h) (chart p)| ≤ Cmetric*|p.1/p.2|^(ce^2)*|p.1|/|p.2|^(k-1) := hbk
      exact ⟨(Hrad k hk₁ hk₃).trans (div_le_div_of_nonneg_right hCrC (by positivity)),
        hKg.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMetricC (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)),
        hKh.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMetricC (Real.rpow_nonneg (abs_nonneg _) _))
            (abs_nonneg _)) (by positivity))⟩
    have hR' : |partialV D (partialV D S.radiusEps) p| ≤ R/|p.2| := by
      apply hR2.trans
      rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one hX), Real.rpow_one, abs_div]
      have hh : S.radiusEps p*|p.1| * (|p.1|/|p.2|)^(ce^2) ≤ M*A := calc
        _ ≤ (M*|p.1|)*|p.1| * (|p.1|/|p.2|)^(ce^2) := by gcongr
        _ = M*(|p.1|^2*(|p.1|/|p.2|)^(ce^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [abs_div] using hScale) (by linarith only [hM])
      calc
        _ = (M₀*(S.radiusEps p*|p.1| * (|p.1|/|p.2|)^(ce^2)))/|p.2| := by ring
        _ ≤ (M*(M*A))/|p.2| := div_le_div_of_nonneg_right
          (mul_le_mul hM₀M hh (by positivity [hr₀]) hMpos.le) hV.le
        _ = R/|p.2| := by dsimp [R]; ring
    obtain ⟨su,suv,suvv⟩ := scalar_null_source_weights hs.2.1 hDomain hp hs.2.2.2.2.1
      hce hM hA hr₀ hrM hScale (grow hU) (grow hUV) (grow hUVV)
    have comm : EqOn (partialV D (partialU D S.phiEps)) (partialU D (partialV D S.phiEps)) D :=
      fun q hq => Calc.partialV_partialU_comm hs.2.1 hClosure
        (hs.2.2.2.2.1.of_le (by norm_num)) hq
    have comm₂ : partialV D (partialV D (partialU D S.phiEps)) p =
        partialU D (partialV D (partialV D S.phiEps)) p := by
      rw [partialV_congr comm hp]
      exact Calc.partialV_partialU_comm hs.2.1 hClosure (contDiffOn_partialV hs.2.2.2.2.1 hs.2.1) hp
    rw [← comm hp] at suv
    rw [← comm₂] at suvv
    obtain ⟨e₀,e₁,e₂⟩ := hNullEq p hp
    have n₀ : N (chart p) = partialU D S.phiEps p := e₀
    have n₁ : partialV B N (chart p) = partialV D (partialU D S.phiEps) p/partialV D S.radiusEps p := e₁
    have n₂ : ((partialV B)^[2] N) (chart p) = _ := e₂
    obtain ⟨W₀,W₁,W₂⟩ := scalar_null_bondi_weights hu hV (hvLower p hp)
      (show 0 ≤ R by dsimp [R]; positivity) (show 0 ≤ 1+M^2*A by positivity) hR' su suv suvv
    rw [n₀,n₁,n₂,abs_div p.1 p.2]
    exact ⟨W₀.trans (div_le_div_of_nonneg_right hNullC hu.le),
      W₁.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hNullC (sq_nonneg _)) (Real.rpow_nonneg (div_nonneg hu.le hV.le) _)),
      W₂.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hNullC (pow_nonneg hu.le (3:ℕ))) (Real.rpow_nonneg (div_nonneg hu.le hV.le) _))⟩
  refine ⟨fun p hp => (hPoint p hp).1, fun p hp => (hPoint p hp).2, ?_, ?_⟩
  · intro p hp
    have hi := Gt36.gt36_injOn hSlices
      (hs.2.2.2.1.differentiableOn (by norm_num))
      (fun q hq => (by norm_num : (0 : ℝ) < 1/4).trans_le (H q hq).1.1)
    rw [show inv (chart p) = p from hi.leftInvOn_invFunOn hp]
    have hM₀C : M₀ ≤ C :=
      (((hM₀M.trans (le_add_of_nonneg_left hCr.le)).trans
        (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))).trans
        (le_add_of_nonneg_right hCmetric)).trans (le_add_of_nonneg_right hCnull)
    have hTwo : 2 ≤ C :=
      ((le_add_of_nonneg_left (add_nonneg hCr.le hMpos.le)).trans
        (le_add_of_nonneg_right hCmetric)).trans (le_add_of_nonneg_right hCnull)
    have hBar := (H p hp).2.1
    refine ⟨(H p hp).2.2.2.1.trans (mul_le_mul_of_nonneg_right hM₀C
      (Real.rpow_nonneg (abs_nonneg _) _)), ?_⟩
    rw [BondiConv2.bondiGammabarConversion, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hpu : |partialU D S.radiusEps p| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [hBar.1,hBar.2])
    exact ((mul_le_mul_of_nonneg_left hpu (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_one _)).trans hTwo

  · have hInitial (v : ℝ) (hv : (uIn,v) ∈ D) (k : ℕ) (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3) :
        |((partialV B)^[k] f) (chart (uIn,v))| ≤ F := by
      apply ((hPoint (uIn,v) hv).1 k hk₁ hk₃).1.trans
      have hvG := (hDomain hv).2
      have hvK := (hsub hv).2.2.2
      have hmv : m ≤ |v| := by
        rw [abs_of_neg hvG]
        exact (min_le_right _ _).trans (by simpa only [neg_neg] using neg_le_neg hvK)
      have hpow : m^2 ≤ |v|^(k-1) := by
        have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk with rfl | rfl | rfl
        · exact (pow_le_pow_left₀ hm.le hm1 2).trans_eq (by norm_num)
        · simpa using (by rw [pow_two]; exact mul_le_of_le_one_right hm.le hm1 : m^2 ≤ m).trans hmv
        · exact pow_le_pow_left₀ hm.le hmv 2
      dsimp only [F,Prod.fst,Prod.snd]
      have hsqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmv) (Real.sqrt_nonneg |uIn|)
      exact div_le_div_of_nonneg_left hC.le (by positivity [hm,hu.2.ne])
        (mul_le_mul hsqrt hpow (sq_nonneg m) (by positivity))
    have hConvert := (bcl_on_compactBondiImage hs.2.1 hCompact hSlices
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1 (fun q hq => (H q hq).1.1)).2
    intro ρ hρ k hk
    obtain ⟨p, hp, hpρ⟩ := hρ
    have hpu : p.1 = uIn := congrArg Prod.fst hpρ
    let v := p.2
    have hpv : (uIn,v) = p := Prod.ext hpu.symm rfl
    have hpI : (uIn,v) ∈ D := hpv.symm ▸ hp
    rw [← hpρ, ← hpv]
    have hFC : F ≤ Cin :=
      (le_add_of_nonneg_right (abs_nonneg (Real.log |uIn|))).trans
        (le_add_of_nonneg_right (mul_nonneg hF.le (abs_nonneg uIn)))
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · change |f (chart (uIn,v))| ≤ Cin
      have hAt : f (chart (uIn,v)) = S.phiEps (uIn,v) := (hConvert (uIn,v) hpI).1
      rw [hAt]
      have haxis : (uIn,uIn) ∈ D := ⟨le_rfl,hpI.2.1,le_rfl,hpI.2.2.1.trans hpI.2.2.2⟩
      have hCenter : |S.phiEps (uIn,uIn)| ≤ |Real.log (|uIn|)| := by
        rw [(hcE.2 _ haxis rfl).2.1, phiCenterLog, abs_mul, abs_neg, ← abs_of_neg hu.2]
        have hc0 := (b0Par_c_sq_mem n hn).1.2
        have hc1 : |c| ≤ 1 := by nlinarith only [hc0,sq_abs c,abs_nonneg c]
        have he := he16.2
        have hec : |cEps c ε| ≤ 1 := by
          rw [cEps, abs_mul, abs_of_nonneg (by linarith only [he])]
          exact (mul_le_of_le_one_left (abs_nonneg c) (by linarith only [he16.1])).trans hc1
        exact mul_le_of_le_one_left (abs_nonneg _) hec
      rcases hpI.2.2.1.eq_or_lt with heq | hlt
      · change uIn = v at heq
        rw [← heq]
        exact hCenter.trans ((le_add_of_nonneg_left hF.le).trans
          (le_add_of_nonneg_right (mul_nonneg hF.le (abs_nonneg uIn))))
      have hSeg : ∀ z ∈ Icc uIn v, (uIn,z) ∈ D :=
        fun z hz => ⟨le_rfl,hpI.2.1,hz.1,hz.2.trans hpI.2.2.2⟩
      have hd (z : ℝ) (hz : z ∈ Icc uIn v) :
          HasDerivWithinAt (fun t => S.phiEps (uIn,t)) (partialV D S.phiEps (uIn,z)) (Icc uIn v) z :=
        trace_hasDerivWithinAt hSeg
          (hs.2.2.2.2.1.differentiableOn (by norm_num) (uIn,z) (hSeg z hz))
      have hb (z : ℝ) (hz : z ∈ Icc uIn v) :
          ‖derivWithin (fun t => S.phiEps (uIn,t)) (Icc uIn v) z‖ ≤ F := by
        rw [(hd z hz).derivWithin (uniqueDiffOn_Icc hlt z hz), Real.norm_eq_abs]
        have hzD := hSeg z hz
        have hdBondi := hInitial z hzD 1 le_rfl (by norm_num)
        simp only [Function.iterate_one] at hdBondi
        have hForm : partialV B f (chart (uIn,z)) =
            partialV D S.phiEps (uIn,z) / partialV D S.radiusEps (uIn,z) :=
          (hConvert (uIn,z) hzD).2.1
        have hr := (H (uIn,z) hzD).1
        have hpos : 0 < partialV D S.radiusEps (uIn,z) :=
          (by norm_num : (0 : ℝ) < 1/4).trans_le hr.1
        rw [hForm, abs_div, abs_of_pos hpos] at hdBondi
        exact ((div_le_iff₀ hpos).mp hdBondi).trans
          (mul_le_of_le_one_right hF.le (hr.2.trans (by norm_num)))
      have hmv := (convex_Icc uIn v).norm_image_sub_le_of_norm_derivWithin_le
        (fun z hz => (hd z hz).differentiableWithinAt) hb
        (show uIn ∈ Icc uIn v from ⟨le_rfl,hlt.le⟩) (show v ∈ Icc uIn v from ⟨hlt.le,le_rfl⟩)
      have hlen : |v-uIn| ≤ |uIn| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hlt.le),abs_of_neg hu.2]
        linarith only [(hDomain hpI).2]
      have hInc : |S.phiEps (uIn,v)-S.phiEps (uIn,uIn)| ≤ F*|v-uIn| := by
        simpa only [Real.norm_eq_abs] using hmv
      calc
        _ ≤ |S.phiEps (uIn,v)-S.phiEps (uIn,uIn)| + |S.phiEps (uIn,uIn)| := by
          have hh := abs_add_le (S.phiEps (uIn,v)-S.phiEps (uIn,uIn)) (S.phiEps (uIn,uIn))
          rwa [sub_add_cancel] at hh
        _ ≤ F*|uIn|+|Real.log (|uIn|)| := add_le_add
          (hInc.trans (mul_le_mul_of_nonneg_left hlen hF.le)) hCenter
        _ ≤ Cin := calc
          _ = F*|uIn|+(0+|Real.log (|uIn|)|) := by rw [zero_add]
          _ ≤ F*|uIn|+(F+|Real.log (|uIn|)|) :=
            add_le_add le_rfl (add_le_add hF.le le_rfl)
          _ = Cin := by exact add_comm _ _
    · exact (hInitial v hpI k hkpos hk).trans hFC

end CriticalCollapse.Cond
