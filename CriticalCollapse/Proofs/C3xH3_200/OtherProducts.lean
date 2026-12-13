module

public import CriticalCollapse.Proofs.C3xH3_200.ExpProducts

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open scoped ENNReal

/-- Graph node C3X-H3: the lapse-source second derivative from lower and top source factors. -/
theorem lapse_second_of_factors {t₀ δ α Λ l B : ℝ} {X : Triple}
    (hu : UniqueDiffOn ℝ (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hl : 1 ≤ l) (hB : 0 ≤ B) (hΛ : |Λ| ≤ l)
    (nE : zNorm α (deltaJ t₀ δ) (fun p => Real.exp (X.2.1 p)) ≤ ENNReal.ofReal l)
    (nw₁ : zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false X.2.1) ≤ ENNReal.ofReal l)
    (nw₂ : zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false X.2.1)) ≤ ENNReal.ofReal l)
    (np : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i X.2.2) ≤ ENNReal.ofReal l)
    (np₁ : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) i X.2.2)) ≤ ENNReal.ofReal l)
    (np₂ : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) i X.2.2))) ≤ ENNReal.ofReal B) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (SmallSet2.Unique.lapseSource Λ t₀ δ X))) ≤
      ENNReal.ofReal (12*l^3*(l+B)) := by
  let D := deltaJ t₀ δ
  let E := fun p => Real.exp (X.2.1 p)
  have hl0 : 0 ≤ l := by linarith
  have hc (i : Bool) : ContDiffOn ℝ 2 (pd D i X.2.2) D := GC3.pd_contDiffOn hu hp i
  have nsq (i : Bool) : zNorm α D (pd D false (pd D false (fun p => pd D i X.2.2 p*pd D i X.2.2 p))) ≤
      ENNReal.ofReal (B*l+2*l*l+l*B) :=
    norm_pd_mul_two hu (hc i) (hc i) false hl0 hl0 hB hl0 hl0 hB (np i) (np₁ i) (np₂ i) (np i) (np₁ i) (np₂ i)
  have nd := norm_word_sub hu [false,false] ((hc false).mul (hc false)) ((hc true).mul (hc true))
    (by positivity : 0 ≤ B*l+2*l*l+l*B) (by positivity : 0 ≤ B*l+2*l*l+l*B) (nsq false) (nsq true)
  have he := pd_exp hu (hw.differentiableOn (by norm_num)) false
  have ne₁ : zNorm α D (pd D false E) ≤ ENNReal.ofReal (l*l) := by
    calc _ = zNorm α D (fun p => E p*pd D false X.2.1 p) := zNorm_congr he
      _ ≤ _ := zNorm_mul_bound hl0 nE nw₁
  have ne₂ : zNorm α D (pd D false (pd D false E)) ≤ ENNReal.ofReal (l*l+l*(l*l)) := by
    calc _ = zNorm α D (pd D false (fun p => E p*pd D false X.2.1 p)) := zNorm_congr (GC3.pd_congr he false)
      _ ≤ _ := norm_pd_mul hu (hw.exp.differentiableOn (by norm_num))
        ((GC3.pd_contDiffOn hu hw false).differentiableOn (by norm_num)) false
        hl0 hl0 (by positivity) hl0 nE nw₁ ne₁ nw₂
  have ne := norm_word_const_mul hu [false,false] (hw.exp.of_le (by norm_num)) (2*|Λ|) ne₂
  have hn := norm_word_add hu [false,false]
    (((hc false).mul (hc false)).sub ((hc true).mul (hc true)))
    (contDiffOn_const.mul (hw.exp.of_le (by norm_num))) (by positivity) (by positivity) nd ne
  have hEq : SmallSet2.Unique.lapseSource Λ t₀ δ X =
      (fun p => (pd D false X.2.2 p*pd D false X.2.2 p-pd D true X.2.2 p*pd D true X.2.2 p)+2*|Λ| *E p) := by
    funext p; simp [SmallSet2.Unique.lapseSource,E,pd,D,pow_two]
  rw [hEq]
  refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  have h1 : l ≤ l^3 := by simpa only [pow_one] using pow_le_pow_right₀ hl (by norm_num : 1 ≤ 3)
  have h2 : l^2 ≤ l^4 := pow_le_pow_right₀ hl (by norm_num : 2 ≤ 4)
  have h3 : l^3 ≤ l^4 := pow_le_pow_right₀ hl (by norm_num : 3 ≤ 4)
  have hx := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 2*(l*l+l*(l*l)) by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h1 hB]

/-- Graph node C3X-H3: a scalar-source summand has only one top factor in its second time derivative. -/
theorem scalar_term_second {D : Set (ℝ × ℝ)} {α l B : ℝ} {Q a b : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ D) (hQ : ContDiffOn ℝ 2 Q D)
    (ha : ContDiffOn ℝ 2 a D) (hb : ContDiffOn ℝ 2 b D)
    (hl : 0 ≤ l) (hB : 0 ≤ B)
    (nQ : zNorm α D Q ≤ ENNReal.ofReal l)
    (nQ₁ : zNorm α D (pd D false Q) ≤ ENNReal.ofReal l)
    (nQ₂ : zNorm α D (pd D false (pd D false Q)) ≤ ENNReal.ofReal l)
    (na : zNorm α D a ≤ ENNReal.ofReal l)
    (na₁ : zNorm α D (pd D false a) ≤ ENNReal.ofReal l)
    (na₂ : zNorm α D (pd D false (pd D false a)) ≤ ENNReal.ofReal B)
    (nb : zNorm α D b ≤ ENNReal.ofReal l)
    (nb₁ : zNorm α D (pd D false b) ≤ ENNReal.ofReal l)
    (nb₂ : zNorm α D (pd D false (pd D false b)) ≤ ENNReal.ofReal B) :
    zNorm α D (pd D false (pd D false (fun p => Q p*(a p*b p)))) ≤
      ENNReal.ofReal (7*l^3+2*l^2*B) := by
  have n₀ := zNorm_mul_bound hl na nb
  have n₁ := norm_pd_mul hu (ha.differentiableOn (by norm_num)) (hb.differentiableOn (by norm_num))
    false hl hl hl hl na nb na₁ nb₁
  have n₂ := norm_pd_mul_two hu ha hb false hl hl hB hl hl hB na na₁ na₂ nb nb₁ nb₂
  have hn := norm_pd_mul_two hu hQ (ha.mul hb) false hl hl hl
    (by positivity) (by positivity) (by positivity) nQ nQ₁ nQ₂ n₀ n₁ n₂
  exact hn.trans_eq (by congr 1; ring)

/-- Graph node C3X-H3: the scalar-source second derivative from actual R, Q and scalar factors. -/
theorem scalar_second_of_factors {t₀ δ α l B : ℝ} {X : Triple}
    (hu : UniqueDiffOn ℝ (deltaJ t₀ δ))
    (hR : ContDiffOn ℝ 3 (loc4R t₀ δ X.1) (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hRp : ∀ p ∈ deltaJ t₀ δ, loc4R t₀ δ X.1 p ≠ 0)
    (hl : 0 ≤ l) (hB : 0 ≤ B)
    (nQ : zNorm α (deltaJ t₀ δ) (fun p => (loc4R t₀ δ X.1 p)⁻¹) ≤ ENNReal.ofReal l)
    (nQ₁ : zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (fun p => (loc4R t₀ δ X.1 p)⁻¹)) ≤ ENNReal.ofReal l)
    (nQ₂ : zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (fun p => (loc4R t₀ δ X.1 p)⁻¹))) ≤ ENNReal.ofReal l)
    (nR : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (loc4R t₀ δ X.1)) ≤ ENNReal.ofReal l)
    (nR₁ : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) i (loc4R t₀ δ X.1))) ≤ ENNReal.ofReal l)
    (nR₂ : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) i (loc4R t₀ δ X.1)))) ≤ ENNReal.ofReal B)
    (np : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i X.2.2) ≤ ENNReal.ofReal l)
    (np₁ : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) i X.2.2)) ≤ ENNReal.ofReal l)
    (np₂ : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) i X.2.2))) ≤ ENNReal.ofReal B) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (SmallSet2.Unique.scalarSource t₀ δ X))) ≤
      ENNReal.ofReal (18*l^2*(l+B)) := by
  let D := deltaJ t₀ δ
  let Q := fun p => (loc4R t₀ δ X.1 p)⁻¹
  let a := fun i => pd D i (loc4R t₀ δ X.1)
  let b := fun i => pd D i X.2.2
  have cQ : ContDiffOn ℝ 2 Q D := (hR.of_le (by norm_num)).inv hRp
  have ca (i : Bool) : ContDiffOn ℝ 2 (a i) D := GC3.pd_contDiffOn hu hR i
  have cb (i : Bool) : ContDiffOn ℝ 2 (b i) D := GC3.pd_contDiffOn hu hp i
  have nn (i : Bool) := scalar_term_second hu cQ (ca i) (cb i) hl hB
    nQ nQ₁ nQ₂ (nR i) (nR₁ i) (nR₂ i) (np i) (np₁ i) (np₂ i)
  have hn := norm_word_sub hu [false,false] (cQ.mul ((ca false).mul (cb false)))
    (cQ.mul ((ca true).mul (cb true))) (by positivity) (by positivity) (nn false) (nn true)
  have he : SmallSet2.Unique.scalarSource t₀ δ X =
      (fun p => Q p*(a false p*b false p)-Q p*(a true p*b true p)) := by
    funext p; dsimp [SmallSet2.Unique.scalarSource,Q,a,b,pd]; ring
  rw [he]
  exact hn.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sq_nonneg l) hB, pow_nonneg hl 3]))

end CriticalCollapse.C3xH3_200
