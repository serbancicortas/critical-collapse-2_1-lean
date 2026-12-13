module

public import CriticalCollapse.Proofs.BnChainB.Weights
public import CriticalCollapse.Proofs.YClass.Defs
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set

/-- Graph nodes BNCD-THM and BNC-D, finite-piece assembly
: the six one-sided closed
pieces share one compact-parameter constant. The radius, zeroth-order
scalar, first-u, pure-xi and mixed rows are all retained explicitly.
This analytic assembly does not identify row assumptions with full
graph predecessors or discharge the H5/H6 suppliers. -/
theorem bncdThm_six_piece_assembly {J : Set ℝ} {δ : ℝ}
    {R : ℝ → Set (ℝ × ℝ)} {P : Fin 6 → ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hRadius : ∃ m > 0, ∀ ε ∈ J, ∀ p ∈ R ε,
      m ≤ partialV (R ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
        ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ r ε p)
    (hZero : ∃ Z > 0, ∀ ε ∈ J, ∀ p ∈ R ε,
      Z⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ Z ∧ 0 ≤ r ε p ∧ r ε p ≤ Z ∧
      |partialV (R ε) (r ε) p|+|partialV (R ε) (φ ε) p|+
        |partialV (R ε) (fun q => Real.log (Ω ε q)) p|+|φ ε p| ≤ Z)
    (hFirstU : ∃ U > 0, ∀ ε ∈ J, ∀ p ∈ R ε,
      |partialU (R ε) (r ε) p|+|partialU (R ε) (φ ε) p|+
        |partialU (R ε) (fun q => Real.log (Ω ε q)) p| ≤ U)
    (hPieceRows : ∀ i : Fin 6, ∃ M > 0, ∀ ε ∈ J,
      ∀ p ∈ P i ε, δ ≤ p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ M) ∧
        (∀ k ≤ 2, |partialU (P i ε) (((partialV (P i ε))^[k]) f) p| ≤ M)) :
    ∃ m > 0, ∃ C > 0,
      (∀ ε ∈ J, ∀ p ∈ R ε,
        m ≤ partialV (R ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
        (∀ d > 0, d ≤ p.2-p.1 → m*d ≤ r ε p) ∧
        C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C ∧ 0 ≤ r ε p ∧ r ε p ≤ C ∧ |φ ε p| ≤ C ∧
        |partialU (R ε) (r ε) p|+|partialV (R ε) (r ε) p| ≤ C ∧
        |partialU (R ε) (φ ε) p|+|partialV (R ε) (φ ε) p| ≤ C ∧
        |partialU (R ε) (fun q => Real.log (Ω ε q)) p|+
          |partialV (R ε) (fun q => Real.log (Ω ε q)) p| ≤ C) ∧
      (∀ i : Fin 6, ∀ ε ∈ J, ∀ p ∈ P i ε, δ ≤ p.2-p.1 →
        ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          (∀ k ≤ 3, |((partialV (P i ε))^[k] f) p| ≤ C) ∧
          (∀ k ≤ 2, |partialU (P i ε) (((partialV (P i ε))^[k]) f) p| ≤ C)) := by
  classical
  obtain ⟨m,hm,hRadius⟩ := hRadius
  obtain ⟨Z,hZ,hZero⟩ := hZero
  obtain ⟨U,hU,hFirstU⟩ := hFirstU
  choose M hM hRows using hPieceRows
  let S : ℝ := ∑ i : Fin 6, M i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => (hM i).le)
  let C := Z+U+1+S
  have hC : 0 < C := by dsimp [C]; linarith
  have hZC : Z ≤ C := by dsimp [C]; linarith
  have hUC : U+Z ≤ C := by dsimp [C]; linarith
  have hMC (i : Fin 6) : M i ≤ C := by
    have hi : M i ≤ S := Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  refine ⟨m,hm,C,hC,?_,?_⟩
  · intro ε hε p hp
    obtain ⟨hrv,hrr,hoff⟩ := hRadius ε hε p hp
    obtain ⟨hΩlo,hΩhi,hr0,hrhi,hxi⟩ := hZero ε hε p hp
    have hu := hFirstU ε hε p hp
    refine ⟨hrv,hrr,hoff,((inv_le_inv₀ hC hZ).mpr hZC).trans hΩlo,
      hΩhi.trans hZC,hr0,hrhi.trans hZC,?_,?_,?_,?_⟩
    all_goals linarith [abs_nonneg (partialU (R ε) (r ε) p),
      abs_nonneg (partialU (R ε) (φ ε) p),
      abs_nonneg (partialU (R ε) (fun q => Real.log (Ω ε q)) p),
      abs_nonneg (partialV (R ε) (r ε) p),abs_nonneg (partialV (R ε) (φ ε) p),
      abs_nonneg (partialV (R ε) (fun q => Real.log (Ω ε q)) p),abs_nonneg (φ ε p)]
  · intro i ε hε p hp haway f hf
    obtain ⟨hv,hu⟩ := hRows i ε hε p hp haway f hf
    exact ⟨fun k hk => (hv k hk).trans (hMC i),fun k hk => (hu k hk).trans (hMC i)⟩

/-- Graph node BNC-D, BNC-F6:
the fixed-epsilon loss is monotone in the inverse cutoff size and
has the explicit compact-J bound supplied by BN-01. No negative
power of V on a region meeting V=0 is asserted. -/
theorem bncD_fixed_factors {εa εb : ℝ} (hεa : 0 < εa) :
    AntitoneOn (fun U : ℝ => U^(-20 : ℝ)) (Ioi 0) ∧
      ∀ ε ∈ Icc εa εb,
        |Elem.uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
        ∀ U, |Elem.uEps ε| ≤ U → U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa)) := by
  refine ⟨?_,?_⟩
  · intro U hU V _ hUV
    exact Real.rpow_le_rpow_of_nonpos hU hUV (by norm_num)
  · intro ε hε
    have h := BnChainB.bncdW_fixed_epsilon hεa hε (U := |Elem.uEps ε|) le_rfl
    exact ⟨h.1,fun U hU => (BnChainB.bncdW_fixed_epsilon hεa hε hU).2⟩

/-- Graph node BN-05f, last finite-sum assembly
:
the seven xi-heavy entries, two second-u entries and one third-u
entry give all ten derivative pairs. The final constant also controls
both positive lower bounds and the C4 chart/inverse norms. Inputs
are analytic rows; no row is passed off as a complete predecessor. -/
theorem bn05f_sum_assembly {J : Set ℝ} {R : ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {A B E μ K H : ℝ}
    {Htilde : ℝ → ℝ} {chart inverse : ℝ → ℝ → ℝ}
    (hμ : 0 < μ)
    (hXiHeavy : ∀ ε ∈ J, ∀ p ∈ R ε, ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
      |((partialU (R ε))^[i] ((partialV (R ε))^[j] (Ω ε))) p|+
      |((partialU (R ε))^[i] ((partialV (R ε))^[j] (r ε))) p|+
      |((partialU (R ε))^[i] ((partialV (R ε))^[j] (φ ε))) p| ≤ A)
    (hSecondU : ∀ ε ∈ J, ∀ p ∈ R ε, ∀ j ≤ 1,
      |((partialU (R ε))^[2] ((partialV (R ε))^[j] (Ω ε))) p|+
      |((partialU (R ε))^[2] ((partialV (R ε))^[j] (r ε))) p|+
      |((partialU (R ε))^[2] ((partialV (R ε))^[j] (φ ε))) p| ≤ B)
    (hThirdU : ∀ ε ∈ J, ∀ p ∈ R ε,
      |((partialU (R ε))^[3] (Ω ε)) p|+
      |((partialU (R ε))^[3] (r ε)) p|+
      |((partialU (R ε))^[3] (φ ε)) p| ≤ E)
    (hLower : ∀ ε ∈ J, ∀ p ∈ R ε, μ ≤ Ω ε p ∧ μ ≤ partialV (R ε) (r ε) p)
    (hCharts : ∀ ε ∈ J,
      YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ K) :
    ∃ C > 0,
      (∀ ε ∈ J, ∀ p ∈ R ε,
        (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
          (|((partialU (R ε))^[i] ((partialV (R ε))^[j] (Ω ε))) p|+
           |((partialU (R ε))^[i] ((partialV (R ε))^[j] (r ε))) p|+
           |((partialU (R ε))^[i] ((partialV (R ε))^[j] (φ ε))) p|)) ≤ C ∧
        C⁻¹ ≤ Ω ε p ∧ C⁻¹ ≤ partialV (R ε) (r ε) p) ∧
      ∀ ε ∈ J,
        YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ C := by
  let M := max A (max B E)
  let C := max (max 1 (10*M)) (max μ⁻¹ K)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  have hsum : 10*M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hμC : μ⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCμ : C⁻¹ ≤ μ := (inv_le_comm₀ hC hμ).mpr hμC
  refine ⟨C,hC,?_,fun ε hε => (hCharts ε hε).trans hKC⟩
  intro ε hε p hp
  refine ⟨?_,hCμ.trans (hLower ε hε p hp).1,hCμ.trans (hLower ε hε p hp).2⟩
  calc
    _ ≤ ∑ i ∈ Finset.range 4, ∑ _j ∈ Finset.range (4-i), M := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hi' : i < 4 := Finset.mem_range.mp hi
      have hj' : j < 4-i := Finset.mem_range.mp hj
      by_cases hi1 : i ≤ 1
      · exact (hXiHeavy ε hε p hp i hi1 j (by omega)).trans (le_max_left _ _)
      · by_cases hi2 : i=2
        · subst i
          exact (hSecondU ε hε p hp j (by omega)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · have hi3 : i=3 := by omega
          have hj0 : j=0 := by omega
          subst i; subst j
          exact (hThirdU ε hε p hp).trans ((le_max_right _ _).trans (le_max_right _ _))
    _ = 10*M := by norm_num [Finset.sum_range_succ]; ring
    _ ≤ C := hsum

end CriticalCollapse.BnChainC
