module

public import CriticalCollapse.Proofs.Gcc258.BncCalculus
public import CriticalCollapse.Proofs.CtxHol2.WordBounds

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique CentreExt

/-- Graph node BNC09-01S(c), coordinate conversion:
finite coordinate words distribute over a constant multiple on their domain. -/
theorem bnc0901S_word_const_mul {Q : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ Q)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f Q) (c : ℝ) (d : Fin n → Bool) :
    EqOn ((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => c*f p))
      (fun p => c*((List.ofFn d).foldr (fun b g => pd Q b g) f) p) Q := by
  induction n generalizing f with
  | zero => intro p hp; simp
  | succ n ih =>
    intro p hp
    rw [GC3.foldr_ofFn_succ,GC3.foldr_ofFn_succ]
    have he := GtCt14.pd_const_mul hu (GC3.differentiableOn_of_succ hf) c (d (Fin.last n))
    rw [CtxHol.ctxHol_word_congr he _ hp]
    exact ih (GC3.pd_contDiffOn hu hf _) _ hp

/-- Graph node BNC09-01S(c), coordinate conversion:
every order-n null-coordinate derivative is bounded by 2^n times the
uniform radial-time coordinate bound. The linear null reparametrization
and within-triangle derivatives are proved, including the closed edges. -/
theorem bnc0901S_null_word_bound {t₀ δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (deltaJ t₀ δ))
    (hb : ∀ d : Fin n → Bool, ∀ p ∈ deltaJ t₀ δ,
      |((List.ofFn d).foldr (fun b g => pd (deltaJ t₀ δ) b g) f) p| ≤ B) :
    ∀ d : Fin n → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun b g => pd (centreTriangle t₀ (t₀+δ)) b g) (toNullField f)) p| ≤
        (2:ℝ)^n*B := by
  induction n generalizing f with
  | zero =>
    intro d p hp
    have H := hb (fun i => Fin.elim0 i) _ (gtCt14Uniqueness_nullMaps hp)
    simpa only [List.ofFn_zero,List.foldr_nil,pow_zero,one_mul,toNullField,Function.comp_apply] using H
  | succ n ih =>
    let D := deltaJ t₀ δ
    let T := centreTriangle t₀ (t₀+δ)
    have hu := uniqueDiffOn_deltaJ t₀ hδ
    have hT := uniqueDiffOn_centreTriangle (by linarith : t₀ < t₀+δ)
    have hf1 : ContDiffOn ℝ 1 f D := hf.of_le (by exact_mod_cast (by omega : 1 ≤ n+1))
    have htail (b : Bool) : ∀ d : Fin n → Bool, ∀ p ∈ D,
        |((List.ofFn d).foldr (fun b g => pd D b g) (pd D b f)) p| ≤ B := by
      intro d p hp
      have H := hb (Fin.lastCases b d) p hp
      rw [GC3.foldr_ofFn_succ] at H
      simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using H
    have hU := ih (GC3.pd_contDiffOn hu hf true) (htail true)
    have hV := ih (GC3.pd_contDiffOn hu hf false) (htail false)
    have cU := gtCt14Uniqueness_nullRegular (GC3.pd_contDiffOn hu hf true)
    have cV := gtCt14Uniqueness_nullRegular (GC3.pd_contDiffOn hu hf false)
    have hNB : 0 ≤ (2:ℝ)^n*B := mul_nonneg (by positivity) hB
    intro d p hp
    rw [GC3.foldr_ofFn_succ]
    cases hd : d (Fin.last n)
    · have he : EqOn (pd T false (toNullField f))
          (fun p => (1/2:ℝ)*(toNullField (partialV D f) p+toNullField (partialU D f) p)) T := by
        intro q hq
        have H := (gtCt14Uniqueness_nullFirst hδ hf1 hq).2
        change partialV T (toNullField f) q = _
        change partialV T (toNullField f) q = _ at H
        rw [H]
        dsimp only [toNullField,Function.comp_apply]
        ring
      rw [CtxHol.ctxHol_word_congr he _ hp]
      have EC := bnc0901S_word_const_mul hT n (cV.add cU) (1/2) (fun i => d i.castSucc) hp
      change ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (fun p => (1/2:ℝ)*(toNullField (partialV D f) p+toNullField (partialU D f) p))) p =
        (1/2:ℝ)*((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
          (fun p => toNullField (partialV D f) p+toNullField (partialU D f) p)) p at EC
      rw [EC]
      have EA := CtxHol.ctxHol_word_add hT n cV cU (fun i => d i.castSucc) hp
      change ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (fun p => toNullField (partialV D f) p+toNullField (partialU D f) p)) p =
        ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialV D f))) p +
        ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialU D f))) p at EA
      rw [EA,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have H := abs_add_le
        (((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialV D f))) p)
        (((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialU D f))) p)
      have H1 := hV (fun i => d i.castSucc) p hp
      have H2 := hU (fun i => d i.castSucc) p hp
      change |((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (toNullField (partialV D f))) p| ≤ (2:ℝ)^n*B at H1
      change |((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (toNullField (partialU D f))) p| ≤ (2:ℝ)^n*B at H2
      rw [pow_succ]
      change (1/2:ℝ)*|_+_| ≤ _
      nlinarith
    · have he : EqOn (pd T true (toNullField f))
          (fun p => (1/2:ℝ)*(toNullField (partialV D f) p-toNullField (partialU D f) p)) T := by
        intro q hq
        have H := (gtCt14Uniqueness_nullFirst hδ hf1 hq).1
        change partialU T (toNullField f) q = _
        rw [H]
        dsimp only [toNullField,Function.comp_apply]
        ring
      rw [CtxHol.ctxHol_word_congr he _ hp]
      have EC := bnc0901S_word_const_mul hT n (cV.sub cU) (1/2) (fun i => d i.castSucc) hp
      change ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (fun p => (1/2:ℝ)*(toNullField (partialV D f) p-toNullField (partialU D f) p))) p =
        (1/2:ℝ)*((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
          (fun p => toNullField (partialV D f) p-toNullField (partialU D f) p)) p at EC
      rw [EC]
      have EA := CtxHol.ctxHol_word_sub hT n cV cU (fun i => d i.castSucc) hp
      change ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (fun p => toNullField (partialV D f) p-toNullField (partialU D f) p)) p =
        ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialV D f))) p -
        ((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialU D f))) p at EA
      rw [EA,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have H := abs_sub
        (((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialV D f))) p)
        (((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g) (toNullField (partialU D f))) p)
      have H1 := hV (fun i => d i.castSucc) p hp
      have H2 := hU (fun i => d i.castSucc) p hp
      change |((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (toNullField (partialV D f))) p| ≤ (2:ℝ)^n*B at H1
      change |((List.ofFn fun i : Fin n => d i.castSucc).foldr (fun b g => pd T b g)
        (toNullField (partialU D f))) p| ≤ (2:ℝ)^n*B at H2
      rw [pow_succ]
      change (1/2:ℝ)*|_-_| ≤ _
      nlinarith

end CriticalCollapse.Gcc258
