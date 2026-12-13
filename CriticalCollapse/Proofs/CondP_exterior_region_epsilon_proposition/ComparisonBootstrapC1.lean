module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonRows
public import CriticalCollapse.Proofs.CovRootA.JetRestriction
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 C3xCont212 DoubleNull Elem Geom LocRi191 NCData P66ExtA Rrx294

/-- Absolute estimates used in the exterior difference bootstrap. -/
def exteriorComparisonSizeRows (q CS : ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let x := |p.1|
  let β := q+1
  x / CS ≤ r p ∧ r p ≤ CS*x ∧
  CS⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ CS ∧
  x^(q+2) / CS ≤ partialV D r p ∧ partialV D r p ≤ CS*x^(q+2) ∧
  x^q / CS ≤ Ω p ∧ Ω p ≤ CS*x^q ∧
  |partialU D φ p| ≤ CS*x^(-1 : ℝ) ∧
  (∀ j ∈ Icc (1 : ℕ) 2, |((partialV D)^[j]) φ p| ≤ CS*x^((j : ℝ)*β) ∧
    |((partialV D)^[j]) (fun z => Real.log (Ω z)) p| ≤ CS*x^((j : ℝ)*β)) ∧
  (∀ i ∈ Icc (1 : ℕ) 3, |((partialV D)^[i]) r p| ≤ CS*x^((i : ℝ)*β+1)) ∧
  |partialU D (partialV D r) p| ≤ CS*x^β

/-- The weighted radius and lapse estimates give the absolute bootstrap
rows when the incoming cone is small enough. The radius wave equation
supplies the mixed radius derivative. -/
theorem exteriorComparison_sizeRows_of_weighted
    {Λ q C : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hC : 0 < C) (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hu : p.1 ≠ 0) :
    let x := |p.1|
    let CS := max 4 (max C (|Λ| * C * (3/8)))
    C*x^(q+1) ≤ 1/4 →
    |r p-x/2| ≤ C*x^(q+2) →
    |partialU D r p+1/2| ≤ C*x^(q+1) →
    C⁻¹*x^(q+2) ≤ partialV D r p → partialV D r p ≤ C*x^(q+2) →
    C⁻¹*x^q ≤ Ω p → Ω p ≤ C*x^q →
    |partialU D φ p| ≤ C*x^(-1 : ℝ) →
    (∀ j ∈ Icc (1 : ℕ) 2, |((partialV D)^[j]) φ p| ≤ C*x^((j : ℝ)*(q+1)) ∧
      |((partialV D)^[j]) (fun z => Real.log (Ω z)) p| ≤ C*x^((j : ℝ)*(q+1))) →
    (∀ i ∈ Icc (1 : ℕ) 3, |((partialV D)^[i]) r p| ≤ C*x^((i : ℝ)*(q+1)+1)) →
    exteriorComparisonSizeRows q CS D Ω r φ p := by
  intro x CS hx hr hru hrvLo hrvHi hΩLo hΩHi hφ hφV hrV
  have hx₀ : 0 ≤ x := abs_nonneg _
  have hxNe : x ≠ 0 := (abs_pos.mpr hu).ne'
  have h₄ : 4 ≤ CS := le_max_left _ _
  have hCS : 0 < CS := (by norm_num : (0:ℝ) < 4).trans_le h₄
  have hCCS : C ≤ CS := le_max_of_le_right (le_max_left _ _)
  have hRU : 1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 := by
    have h := abs_le.mp (hru.trans hx)
    constructor <;> linarith only [h.1,h.2]
  have hrPow : x^(q+2) = x^(q+1)*x := by
    rw [show q+2 = (q+1)+1 by ring,Real.rpow_add_one hxNe]
  have hrErr : C*x^(q+2) ≤ x/4 := by
    rw [hrPow,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hx hx₀]
  have hr' := abs_le.mp (hr.trans hrErr)
  have hrAbs : x/4 ≤ r p ∧ r p ≤ (3/4)*x := by
    constructor <;> linarith only [hr'.1,hr'.2]
  have hΩPos := hSol.2.2.2.2.2.1 p hp
  have hmix : |partialU D (partialV D r) p| ≤ (|Λ| * C * (3/8))*x^(q+1) := by
    have he := (hSol.2.2.2.2.2.2 p hp).2.1
    rw [show partialU D (partialV D r) p = Λ*Ω p*r p/2 by linarith only [he],
      abs_div,abs_mul,abs_mul,abs_of_pos hΩPos,abs_of_nonneg
        ((div_nonneg hx₀ (by norm_num)).trans hrAbs.1),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      |Λ| * Ω p * r p / 2 ≤ |Λ| * (C*x^q) * ((3/4)*x) / 2 := by
        have hrNonneg := (div_nonneg hx₀ (by norm_num : (0:ℝ) ≤ 4)).trans hrAbs.1
        gcongr
        exact hrAbs.2
      _ = (|Λ| * C * (3/8))*x^(q+1) := by
        rw [Real.rpow_add_one hxNe]
        ring
  have widen {y z : ℝ} (h : y ≤ C*z) (hz : 0 ≤ z) : y ≤ CS*z :=
    h.trans (mul_le_mul_of_nonneg_right hCCS hz)
  exact ⟨(div_le_div_of_nonneg_left hx₀ (by norm_num) h₄).trans hrAbs.1,
    hrAbs.2.trans (mul_le_mul_of_nonneg_right (by linarith only [h₄]) hx₀),
    ((inv_le_inv₀ hCS (by norm_num)).mpr h₄).trans (by simpa only [one_div] using hRU.1),
    hRU.2.trans (by linarith only [h₄]),
    (div_le_div_of_nonneg_left (by positivity) hC hCCS).trans (by simpa only [div_eq_mul_inv,mul_comm] using hrvLo),
    widen hrvHi (by positivity),
    (div_le_div_of_nonneg_left (by positivity) hC hCCS).trans (by simpa only [div_eq_mul_inv,mul_comm] using hΩLo),
    widen hΩHi (by positivity),widen hφ (by positivity),
    fun j hj => ⟨widen (hφV j hj).1 (by positivity),widen (hφV j hj).2 (by positivity)⟩,
    fun i hi => widen (hrV i hi) (by positivity),
    hmix.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity))⟩

theorem exteriorComparison_sizeRows_restrict {Λ q CS : ℝ} {D E : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSub : E ⊆ D) (hE : UniqueDiffOn ℝ E)
    {p : ℝ × ℝ} (hp : p ∈ E)
    (hRows : exteriorComparisonSizeRows q CS D Ω r φ p) :
    exteriorComparisonSizeRows q CS E Ω r φ p := by
  have hP := hSub hp
  have hr := hSol.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have hLog := hSol.2.2.1.log (fun z hz => (hSol.2.2.2.2.2.1 z hz).ne')
  have hrU := Model2.partialU_subset hSub hE hp (hr.differentiableOn (by decide) _ hP)
  have hrV := Model2.partialV_subset hSub hE hp (hr.differentiableOn (by decide) _ hP)
  have hφU := Model2.partialU_subset hSub hE hp (hφ.differentiableOn (by decide) _ hP)
  have hComm : partialU E (partialV E r) p = partialU D (partialV D r) p := by
    calc
      _ = partialU E (partialV D r) p := partialU_congr
        (fun z hz => Model2.partialV_subset hSub hE hz (hr.differentiableOn (by decide) z (hSub hz))) hp
      _ = _ := Model2.partialU_subset hSub hE hp
        ((DoubleNull.contDiffOn_partialV (n := 3) hr hSol.2.1).differentiableOn (by decide) _ hP)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := hRows
  refine ⟨h₁,h₂,?_,?_,?_,?_,h₇,h₈,?_,?_,?_,?_⟩
  · simpa only [hrU] using h₃
  · simpa only [hrU] using h₄
  · simpa only [hrV] using h₅
  · simpa only [hrV] using h₆
  · simpa only [hφU] using h₉
  · intro j hj
    rw [CovRootA.iteratePartialV_subset hSub hSol.2.1 hE j (hφ.of_le (by
      exact_mod_cast (hj.2.trans (by decide : (2 : ℕ) ≤ 3)))) hp,
      CovRootA.iteratePartialV_subset hSub hSol.2.1 hE j (hLog.of_le (by
        exact_mod_cast (hj.2.trans (by decide : (2 : ℕ) ≤ 3)))) hp]
    exact h₁₀ j hj
  · intro i hi
    rw [CovRootA.iteratePartialV_subset hSub hSol.2.1 hE i (hr.of_le (by
      exact_mod_cast (hi.2.trans (by decide : (3 : ℕ) ≤ 4)))) hp]
    exact h₁₁ i hi
  · simpa only [hComm] using h₁₂

/-- Apply the fixed bootstrap and C¹ interfaces to the later incoming
restrictions of one mixed development. The three zero-label comparisons
are on the full supplied solution. All constants are selected before the
incoming cone and before the perturbation. -/
theorem exteriorComparison_bootstrapC1_on_terminal_interval
    (hBoot : Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext)
    (hC1 : Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (η CE CS CD Cω Cη Ccut : ℝ) (hη : η ∈ Ioc (0 : ℝ) ((2-b0alpha n)/4))
    (hCE : 1 ≤ CE) (hCS : 1 ≤ CS) (hCD : 0 < CD) (hCω : 0 < Cω)
    (hCη : 0 < Cη) (hCut : 0 < Ccut) :
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q+1
    let κ := kappaLN n c Λ
    let A := max CE (max (4/κ) 1)
    let κJ := 128*A^2
    let κ₁ := min 1 (κ/(2*CE))*(4:ℝ)^(-(q+2))
    ∃ U CBoot CC1 : ℝ, U ∈ Ioc (0 : ℝ) 1 ∧ 0 < CBoot ∧ 0 < CC1 ∧
    ∀ a ∈ Ico (-U) (0 : ℝ), ∀ V₀ ∈ Ioc (0 : ℝ) (min 1 κJ⁻¹),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    let DB := b0P n a V₀
    let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
    let VSharp := min (κ₁*V₀/2) V₀
    IsDoubleNullSolution 3 Λ DB Ω r φ →
    HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, exteriorComparisonSizeRows q CS D Ω r φ p) →
    ∀ ε ∈ Ioo (0 : ℝ) 1,
    let b := uEps ε
    let old := Icc (b0Vchart n (vCurveEps c Λ ε b)) V₀
    let γ := fun v => Ω (b,v) / derivWithin (fun z => r (b,z)) old v
    let χ := tildeV ε q |b| γ
    let W := χ V₀
    let V := Function.invFunOn χ old
    ∀ s ∈ Ico a b,
    let Q := kR s b 0 VSharp
    let K := kR a b 0 W
    a < b → |b|^η ≤ Ccut*ε →
    VSharp ∈ Ioo 0 V₀ → 2*VSharp ≤ W → W ≤ 1 →
    V 0 = 0 → MapsTo V (Icc 0 W) (Icc 0 V₀) →
    (∀ w ∈ Icc 0 W, derivWithin V (Icc 0 W) w ∈ Icc κJ⁻¹ κJ) →
    ∀ (PT : Set (ℝ × ℝ)) (ΩT rT φT : ℝ × ℝ → ℝ),
    K ⊆ PT → IsDoubleNullSolution 3 Λ PT ΩT rT φT →
    (∀ p ∈ K, exteriorComparisonSizeRows q CS PT ΩT rT φT p) →
    (∀ v ∈ Icc 0 V₀, rT (b,χ v) = r (b,v) ∧ φT (b,χ v) = (1-ε)*φ (b,v) ∧
      ΩT (b,χ v) = |b|^(-(ε*q*(2-ε)))*Ω (b,v)) →
    RightInvOn V χ (Icc 0 W) →
    (∀ u ∈ Icc s b,
      |Gt36.bondiGammabar PT rT (u,0) - Gt36.bondiGammabar DB r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |partialU PT φT (u,0) - (1-ε)*partialU DB φ (u,0)| ≤ CD*ε*|u|^(1-α-η)) →
    (∀ u ∈ Icc s b,
      let bound := Cω*ε*(1+Real.log (1/|u|))
      |Real.log (ΩT (u,0)) - Real.log (Ω (u,0))| ≤ bound ∧
      bound ≤ Cη*ε*|u|^(-η)) →
    (∀ p ∈ Q,
      let x := |p.1|
      |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CBoot*ε*x^(β-η) ∧
      |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CBoot*ε*x^(1-α-η) ∧
      |Real.log (ΩT p) - Real.log (Ω p)| ≤ CBoot*ε*x^(-η) ∧
      |partialV PT rT p - partialV D r p| ≤ CBoot*ε*x^(q+2-η)) ∧
    (∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p ∈ Q,
      let x := |p.1|
      |rT p-r p| ≤ CC1*ε*x^(q+2-loss) ∧
      |partialU PT rT p - partialU D r p| ≤ CC1*ε*(x^(2-loss)+p.2*x^(β-loss)) ∧
      |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CC1*ε*x^(1-α-loss) ∧
      |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CC1*ε*x^(β-loss)) := by
  intro c q α β κ A κJ κ₁
  obtain ⟨U,hU,hU₁,CBoot,hCBoot,boot⟩ := hBoot n hn Λ hΛ η hη CE hCE CS hCS
    CD hCD Cω hCω Cη hCη Ccut hCut
  obtain ⟨CC1,hCC1,c1⟩ := hC1 n hn Λ hΛ η hη CE hCE CS hCS CD hCD CBoot hCBoot
  refine ⟨U,CBoot,CC1,⟨hU,hU₁⟩,hCBoot,hCC1,?_⟩
  intro a ha V₀ hV₀ Ω r φ DB D VSharp hDB hCenter hD hSizeD ε hε b old γ χ W V s hs Q K
    hab hDecay hSharp hWidth hW₁ hV₀' hMap hJac PT ΩT rT φT hPT hSol hSizeT hTrace hInv hEdge hLapse
  have hb : b < 0 := uEps_neg hε.1
  have hW : 0 < W := (by linarith [hSharp.1] : 0 < 2*VSharp).trans_le hWidth
  have hWSharp : VSharp ≤ W := by linarith [hSharp.1]
  have hSmall : VSharp ∈ Ioc (0 : ℝ) 1 :=
    ⟨hSharp.1,hSharp.2.le.trans (hV₀.2.trans (min_le_left _ _))⟩
  let XL := fun w => (r (b,V w),-ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w)),
    (1-ε)*φ (b,V w))
  have hTerm := exteriorComparison_terminalData hb hMap hInv
    (fun _ hv => hD.2.2.2.2.2.1 _ ⟨⟨hab.le,hb⟩,hv⟩) hTrace
  have hPos (p : ℝ × ℝ) (hp : p ∈ K) : 0 < rT p :=
    (div_pos (abs_pos.mpr (hp.1.2.trans_lt hb).ne) (zero_lt_one.trans_le hCS)).trans_le (hSizeT p hp).1
  have hKD₀ : kR a b 0 VSharp ⊆ D := fun _ hp =>
    ⟨⟨hp.1.1,hp.1.2.trans_lt hb⟩,⟨hp.2.1,hp.2.2.trans hSharp.2.le⟩⟩
  have hKD : Q ⊆ D := fun _ hp => hKD₀ ⟨⟨hs.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hQPT : Q ⊆ PT := fun _ hp => hPT ⟨⟨hs.1.trans hp.1.1,hp.1.2⟩,⟨hp.2.1,hp.2.2.trans hWSharp⟩⟩
  have hT2 := gtContU_solution_two hSol
  have hDev := exteriorComparison_development_from_traces hW (PT := K) Subset.rfl
    (Model2.isDoubleNullSolution_mono hSol hPT ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)))
    hPos (XL := XL) hTerm
  have hFlat (u : ℝ) (hu : u ∈ Icc a b) : (u,VSharp/2) ∈ D :=
    hKD₀ (show (u,VSharp/2) ∈ kR a b 0 VSharp from
      ⟨hu,⟨div_nonneg hSharp.1.le (by norm_num),half_le_self hSharp.1.le⟩⟩)
  have hParams := exteriorComparison_laterConeParameters (r := r) (D := D) (VFlat := VSharp/2)
    (by linarith [ha.1,hU₁] : -1 ≤ a) hε (hD.2.2.2.1.differentiableOn (by decide))
    hFlat
    (fun u hu => by
      have h := (hSizeD _ (hFlat u hu)).2.2.1
      have hInvPos : 0 < CS⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hCS)
      linarith only [h,hInvPos])
    (fun u hu => (div_pos (abs_pos.mpr (hu.2.trans_lt hb).ne)
      (zero_lt_one.trans_le hCS)).trans_le (hSizeD _ (hFlat u hu)).1)
  have later (a' : ℝ) (ha' : a' ∈ Ioo s b) :
      let Q' := kR a' b 0 VSharp
      (∀ p ∈ Q', let x := |p.1|
        |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CBoot*ε*x^(β-η) ∧
        |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CBoot*ε*x^(1-α-η) ∧
        |Real.log (ΩT p) - Real.log (Ω p)| ≤ CBoot*ε*x^(-η) ∧
        |partialV PT rT p - partialV D r p| ≤ CBoot*ε*x^(q+2-η)) ∧
      (∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p ∈ Q', let x := |p.1|
        |rT p-r p| ≤ CC1*ε*x^(q+2-loss) ∧
        |partialU PT rT p - partialU D r p| ≤ CC1*ε*(x^(2-loss)+p.2*x^(β-loss)) ∧
        |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CC1*ε*x^(1-α-loss) ∧
        |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CC1*ε*x^(β-loss)) := by
    intro Q'
    have haa' : a' ∈ Ioo a b := ⟨hs.1.trans_lt ha'.1,ha'.2⟩
    let K' := kR a' b 0 W
    have hK'K : K' ⊆ K := fun _ hp => ⟨⟨haa'.1.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
    have hK'PT := hK'K.trans hPT
    have hK'UD : UniqueDiffOn ℝ K' := (uniqueDiffOn_Icc ha'.2).prod (uniqueDiffOn_Icc hW)
    have hQ' : Q' ⊆ D ∩ K' := fun _ hp =>
      ⟨hKD₀ ⟨⟨haa'.1.le.trans hp.1.1,hp.1.2⟩,hp.2⟩,⟨hp.1,⟨hp.2.1,hp.2.2.trans hWSharp⟩⟩⟩
    have hLine (u : ℝ) (hu : u ∈ Icc a' b) : (u,0) ∈ K' := ⟨hu,⟨le_rfl,hW.le⟩⟩
    obtain ⟨ha'₀,hrIn,heps⟩ := hParams a' haa'
    obtain ⟨d,_,_,hdSol,edΩ,edr,edφ⟩ := hDev a' ⟨haa'.1.le,ha'.2⟩
    have hDSize (p) (hp : p ∈ K') := exteriorComparison_sizeRows_restrict hSol hK'PT hK'UD hp
      (hSizeT p (hK'K hp))
    have uEq {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f PT) (p) (hp : p ∈ K') :
        partialU K' f p = partialU PT f p := Model2.partialU_subset hK'PT hK'UD hp (hf p (hK'PT hp))
    have vEq {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f PT) (p) (hp : p ∈ K') :
        partialV K' f p = partialV PT f p := Model2.partialV_subset hK'PT hK'UD hp (hf p (hK'PT hp))
    have hr := hSol.2.2.2.1.differentiableOn (by decide)
    have hφ := hSol.2.2.2.2.1.differentiableOn (by decide)
    have hEdge' (u) (hu : u ∈ Icc a' b) := hEdge u ⟨ha'.1.le.trans hu.1,hu.2⟩
    have hb' := boot a ha V₀ hV₀ Ω r φ hDB hCenter hD hSizeD (r (a',VSharp/2)) hrIn
      a' ha'₀ rfl ε heps ha'.2 hb hDecay hSmall hSharp.2 hWidth hW₁ hQ' hV₀' hMap hJac
      PT ΩT rT φT hT2 (fun u hu => hK'PT (hLine u hu)) d hdSol
      (by
        intro p hp
        change exteriorComparisonSizeRows q CS K' d.lapse d.radius d.scalar p
        rw [edΩ,edr,edφ]
        exact hDSize p hp)
      (fun u hu => by
        refine ⟨(hEdge' u hu).1,(hEdge' u hu).2,?_,?_,congrFun edΩ (u,0)⟩
        · rw [edr]; exact uEq hr (u,0) (hLine u hu)
        · rw [edφ]; exact uEq hφ (u,0) (hLine u hu))
      (fun u hu => hLapse u ⟨ha'.1.le.trans hu.1,hu.2⟩)
    have hC1' := c1 U ⟨hU,hU₁⟩ a ha V₀ hV₀ Ω r φ hDB hD (r (a',VSharp/2)) hrIn
      a' ha'₀ rfl ε heps ha'.2 hb hSmall hQ' hV₀'
      PT ΩT rT φT hT2 (fun u hu => hK'PT (hLine u hu)) d hdSol
      (fun p hp => by
        rw [edΩ]
        exact ⟨(hSizeD p (hQ' hp).1).1,(hSizeD p (hQ' hp).1).2.1,
          (hSizeD p (hQ' hp).1).2.2.2.2.2.2.1,(hSizeD p (hQ' hp).1).2.2.2.2.2.2.2.1,
          (hSizeT p (hK'K (hQ' hp).2)).2.2.2.2.2.2.1,
          (hSizeT p (hK'K (hQ' hp).2)).2.2.2.2.2.2.2.1⟩)
      (fun u hu => by
        refine ⟨(hEdge' u hu).1,?_⟩
        rw [edr]
        exact uEq hr (u,0) (hLine u hu))
      (fun p hp => let h := hb' p hp; ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
    refine ⟨?_,?_⟩
    · intro p hp
      have h : |partialV K' φT p - (1-ε)*partialV D φ p| ≤ CBoot*ε*|p.1|^(β-η) ∧
          |partialU K' φT p - (1-ε)*partialU D φ p| ≤ CBoot*ε*|p.1|^(1-α-η) ∧
          |Real.log (ΩT p) - Real.log (Ω p)| ≤ CBoot*ε*|p.1|^(-η) ∧
          |partialV K' rT p - partialV D r p| ≤ CBoot*ε*|p.1|^(q+2-η) := by
        have h := hb' p hp
        rw [edΩ,edr,edφ] at h
        exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
      rw [vEq hφ p (hQ' hp).2,uEq hφ p (hQ' hp).2,vEq hr p (hQ' hp).2] at h
      exact h
    · intro loss hLoss p hp
      have h := hC1' loss hLoss p hp
      change |d.radius p-r p| ≤ CC1*ε*|p.1|^(q+2-loss) ∧
        |partialU K' d.radius p - partialU D r p| ≤
          CC1*ε*(|p.1|^(2-loss)+p.2*|p.1|^(β-loss)) ∧
        |partialU K' d.scalar p - (1-ε)*partialU D φ p| ≤ CC1*ε*|p.1|^(1-α-loss) ∧
        |partialV K' d.scalar p - (1-ε)*partialV D φ p| ≤ CC1*ε*|p.1|^(β-loss) at h
      rwa [edr,edφ,uEq hr p (hQ' hp).2,uEq hφ p (hQ' hp).2,vEq hφ p (hQ' hp).2] at h
  have power (s : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^s) Q :=
    continuous_fst.abs.continuousOn.rpow_const fun p hp =>
      Or.inl (abs_pos.mpr ((hp.1.2.trans_lt hb).ne)).ne'
  have rU {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hE : UniqueDiffOn ℝ E)
      (hf : ContDiffOn ℝ 2 f E) (hQ : Q ⊆ E) : ContinuousOn (partialU E f) Q :=
    (DoubleNull.contDiffOn_partialU (n := 1) hf hE).continuousOn.mono hQ
  have rV {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hE : UniqueDiffOn ℝ E)
      (hf : ContDiffOn ℝ 2 f E) (hQ : Q ⊆ E) : ContinuousOn (partialV E f) Q :=
    (DoubleNull.contDiffOn_partialV (n := 1) hf hE).continuousOn.mono hQ
  have hφTU := rU hSol.2.1 (hSol.2.2.2.2.1.of_le (by decide)) hQPT
  have hφTV := rV hSol.2.1 (hSol.2.2.2.2.1.of_le (by decide)) hQPT
  have hφU := rU hD.2.1 (hD.2.2.2.2.1.of_le (by decide)) hKD
  have hφV := rV hD.2.1 (hD.2.2.2.2.1.of_le (by decide)) hKD
  have hrTU := rU hSol.2.1 (hSol.2.2.2.1.of_le (by decide)) hQPT
  have hrTV := rV hSol.2.1 (hSol.2.2.2.1.of_le (by decide)) hQPT
  have hrU := rU hD.2.1 (hD.2.2.2.1.of_le (by decide)) hKD
  have hrV := rV hD.2.1 (hD.2.2.2.1.of_le (by decide)) hKD
  have hLogT := (hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')).continuousOn.mono hQPT
  have hLog := (hD.2.2.1.log (fun p hp => (hD.2.2.2.2.2.1 p hp).ne')).continuousOn.mono hKD
  have ext {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f Q) (hg : ContinuousOn g Q)
      (h : ∀ a' ∈ Ioo s b, ∀ p ∈ kR a' b 0 VSharp, f p ≤ g p) :
      ∀ p ∈ Q, f p ≤ g p := exteriorComparison_extend_to_incoming hs.2 hf hg h
  have hB1 := ext (hφTV.sub (continuousOn_const.mul hφV)).abs
    (continuousOn_const.mul (power (β-η))) (fun a' ha' p hp => ((later a' ha').1 p hp).1)
  have hB2 := ext (hφTU.sub (continuousOn_const.mul hφU)).abs
    (continuousOn_const.mul (power (1-α-η))) (fun a' ha' p hp => ((later a' ha').1 p hp).2.1)
  have hB3 := ext (hLogT.sub hLog).abs (continuousOn_const.mul (power (-η)))
    (fun a' ha' p hp => ((later a' ha').1 p hp).2.2.1)
  have hB4 := ext (hrTV.sub hrV).abs (continuousOn_const.mul (power (q+2-η)))
    (fun a' ha' p hp => ((later a' ha').1 p hp).2.2.2)
  refine ⟨fun p hp => ⟨hB1 p hp,hB2 p hp,hB3 p hp,hB4 p hp⟩,?_⟩
  intro loss hLoss
  have hR := (hSol.2.2.2.1.continuousOn.mono hQPT).sub (hD.2.2.2.1.continuousOn.mono hKD)
  have hC₁ := ext hR.abs (continuousOn_const.mul (power (q+2-loss)))
    (fun a' ha' p hp => ((later a' ha').2 loss hLoss p hp).1)
  have hC₂ := ext (hrTU.sub hrU).abs
    (continuousOn_const.mul ((power (2-loss)).add (continuous_snd.continuousOn.mul (power (β-loss)))))
    (fun a' ha' p hp => ((later a' ha').2 loss hLoss p hp).2.1)
  have hC₃ := ext (hφTU.sub (continuousOn_const.mul hφU)).abs
    (continuousOn_const.mul (power (1-α-loss))) (fun a' ha' p hp => ((later a' ha').2 loss hLoss p hp).2.2.1)
  have hC₄ := ext (hφTV.sub (continuousOn_const.mul hφV)).abs
    (continuousOn_const.mul (power (β-loss))) (fun a' ha' p hp => ((later a' ha').2 loss hLoss p hp).2.2.2)
  exact fun p hp => ⟨hC₁ p hp,hC₂ p hp,hC₃ p hp,hC₄ p hp⟩

/-- The full attained rectangle, obtained by taking the original incoming cone
as the left endpoint of the comparison interval. -/
theorem exteriorComparison_bootstrapC1_from_edge
    (hBoot : Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext)
    (hC1 : Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (η CE CS CD Cω Cη Ccut : ℝ) (hη : η ∈ Ioc (0 : ℝ) ((2-b0alpha n)/4))
    (hCE : 1 ≤ CE) (hCS : 1 ≤ CS) (hCD : 0 < CD) (hCω : 0 < Cω)
    (hCη : 0 < Cη) (hCut : 0 < Ccut) :
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q+1
    let κ := kappaLN n c Λ
    let A := max CE (max (4/κ) 1)
    let κJ := 128*A^2
    let κ₁ := min 1 (κ/(2*CE))*(4:ℝ)^(-(q+2))
    ∃ U CBoot CC1 : ℝ, U ∈ Ioc (0 : ℝ) 1 ∧ 0 < CBoot ∧ 0 < CC1 ∧
    ∀ a ∈ Ico (-U) (0 : ℝ), ∀ V₀ ∈ Ioc (0 : ℝ) (min 1 κJ⁻¹),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    let DB := b0P n a V₀
    let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
    let VSharp := min (κ₁*V₀/2) V₀
    IsDoubleNullSolution 3 Λ DB Ω r φ →
    HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, exteriorComparisonSizeRows q CS D Ω r φ p) →
    ∀ ε ∈ Ioo (0 : ℝ) 1,
    let b := uEps ε
    let old := Icc (b0Vchart n (vCurveEps c Λ ε b)) V₀
    let γ := fun v => Ω (b,v) / derivWithin (fun z => r (b,z)) old v
    let χ := tildeV ε q |b| γ
    let W := χ V₀
    let V := Function.invFunOn χ old
    let Q := kR a b 0 VSharp
    let K := kR a b 0 W
    a < b → |b|^η ≤ Ccut*ε →
    VSharp ∈ Ioo 0 V₀ → 2*VSharp ≤ W → W ≤ 1 →
    V 0 = 0 → MapsTo V (Icc 0 W) (Icc 0 V₀) →
    (∀ w ∈ Icc 0 W, derivWithin V (Icc 0 W) w ∈ Icc κJ⁻¹ κJ) →
    ∀ (PT : Set (ℝ × ℝ)) (ΩT rT φT : ℝ × ℝ → ℝ),
    K ⊆ PT → IsDoubleNullSolution 3 Λ PT ΩT rT φT →
    (∀ p ∈ K, exteriorComparisonSizeRows q CS PT ΩT rT φT p) →
    (∀ v ∈ Icc 0 V₀, rT (b,χ v) = r (b,v) ∧ φT (b,χ v) = (1-ε)*φ (b,v) ∧
      ΩT (b,χ v) = |b|^(-(ε*q*(2-ε)))*Ω (b,v)) →
    RightInvOn V χ (Icc 0 W) →
    (∀ u ∈ Icc a b,
      |Gt36.bondiGammabar PT rT (u,0) - Gt36.bondiGammabar DB r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |partialU PT φT (u,0) - (1-ε)*partialU DB φ (u,0)| ≤ CD*ε*|u|^(1-α-η)) →
    (∀ u ∈ Icc a b,
      let bound := Cω*ε*(1+Real.log (1/|u|))
      |Real.log (ΩT (u,0)) - Real.log (Ω (u,0))| ≤ bound ∧
      bound ≤ Cη*ε*|u|^(-η)) →
    (∀ p ∈ Q,
      let x := |p.1|
      |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CBoot*ε*x^(β-η) ∧
      |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CBoot*ε*x^(1-α-η) ∧
      |Real.log (ΩT p) - Real.log (Ω p)| ≤ CBoot*ε*x^(-η) ∧
      |partialV PT rT p - partialV D r p| ≤ CBoot*ε*x^(q+2-η)) ∧
    (∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p ∈ Q,
      let x := |p.1|
      |rT p-r p| ≤ CC1*ε*x^(q+2-loss) ∧
      |partialU PT rT p - partialU D r p| ≤ CC1*ε*(x^(2-loss)+p.2*x^(β-loss)) ∧
      |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CC1*ε*x^(1-α-loss) ∧
      |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CC1*ε*x^(β-loss)) := by
  intro c q α β κ A κJ κ₁
  obtain ⟨U,CB,CC,hU,hB,hC,run⟩ := exteriorComparison_bootstrapC1_on_terminal_interval hBoot hC1
    n hn Λ hΛ η CE CS CD Cω Cη Ccut hη hCE hCS hCD hCω hCη hCut
  refine ⟨U,CB,CC,hU,hB,hC,?_⟩
  intro a ha V₀ hV₀ Ω r φ DB D VSharp hDB hCenter hD hSizeD ε hε b old γ χ W V Q K
    hab
  exact run a ha V₀ hV₀ Ω r φ hDB hCenter hD hSizeD ε hε a ⟨le_rfl,hab⟩ hab

end CriticalCollapse.Cond
