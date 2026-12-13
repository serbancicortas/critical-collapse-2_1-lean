module

public import CriticalCollapse.Proofs.Ctx202.DifferenceSources
public import CriticalCollapse.Proofs.Ctx202.MetricFactors

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-X1: the actual lapse-source
difference satisfies its displayed Z bound. -/
theorem ctxX1_lapseSource_difference {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1)) :
    let D := deltaJ t₀ δ
    let l := ellOne k α D X Y
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    let Z := (levelOneSize α D (deltaTriple X Y)).toReal
    zNorm α D (fun p => lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p) ≤
      ENNReal.ofReal (40*k^3*l*(L+Z)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let l := ellOne k α D X Y
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let Z := (levelOneSize α D (deltaTriple X Y)).toReal
  let B := L+Z
  have hk := hbX.1
  have hk0 : 0 ≤ k := by linarith
  have hL0 := gtCt14L_nonneg D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := add_nonneg hL0 hZ0
  have hl : 4*k ≤ l := by
    dsimp [l,ellOne]
    linarith [ENNReal.toReal_nonneg (a := levelOneSize α D X),ENNReal.toReal_nonneg (a := levelOneSize α D Y)]
  have hl0 : 0 ≤ l := (by positivity : 0 ≤ 4*k).trans hl
  have hl1 : 1 ≤ l := by linarith
  obtain ⟨hbaseX,hbaseY⟩ := ctxX1_base_factors hδ hα hα1 hX hY hbX hbY
  have hd := (ctxX1_first_differences hδ hα1 hX hY).1
  have hsq (j : Bool) : zNorm α D
      (fun p => (pd D j X.2.2 p)^2-(pd D j Y.2.2 p)^2) ≤ ENNReal.ofReal (2*l*B) := by
    have hh := zNorm_product_difference hl0 hl0 hB0 hB0 (hbaseY j).1 (hbaseX j).1 (hd j) (hd j)
    simpa only [pow_two,show B*l+l*B=2*l*B by ring] using hh
  have hExp := ctxX1_exp_difference hδ hδ1 hα hα1 hX hY hbX hbY
  have hE := zNorm_const_mul_bound (2*|Λ|) hExp
  have he : (fun p => lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p) =
      (fun p => ((pd D false X.2.2 p)^2-(pd D false Y.2.2 p)^2)-
        ((pd D true X.2.2 p)^2-(pd D true Y.2.2 p)^2)+
        2*|Λ| *(Real.exp (X.2.1 p)-Real.exp (Y.2.1 p))) := by
    funext p
    dsimp [lapseSource,pd]
    ring
  rw [he]
  refine ((zNorm_add α D _ _).trans (add_le_add
    ((zNorm_sub α D _ _).trans (add_le_add (hsq false) (hsq true))) hE)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  apply ENNReal.ofReal_le_ofReal
  have hk3 : 1 ≤ k^3 := one_le_pow₀ hk
  have h1 : 4*l*B ≤ 4*k^3*l*B := by gcongr; linarith
  have h2 : 32*|Λ| *k^2*L ≤ 32*k^3*l*B := by
    calc 32*|Λ| *k^2*L ≤ 32*k*k^2*B := by gcongr; exact hbX.2.1; exact le_add_of_nonneg_right hZ0
      _ ≤ 32*k^3*l*B := by nlinarith [mul_nonneg (by positivity : 0 ≤ 32*k^3*B) (by linarith : 0 ≤ l-1)]
  dsimp only [l,L,Z,B] at *
  nlinarith [mul_nonneg (by positivity : 0 ≤ k^3*l) hB0]

/-- Graph node CTX-X1 (281): radius and its first
partials have Z norm at most 4k under the node's lower-order carrier. -/
theorem ctxX1_radius_base {Λ α t₀ δ k : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hb : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zNorm α (deltaJ t₀ δ) X.1 ≤ ENNReal.ofReal (4*k) ∧
    ∀ j, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.1) ≤ ENNReal.ofReal (4*k) := by
  have hk0 : 0 ≤ k := by linarith [hb.1]
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  refine ⟨ctxL1_zNorm_le_four hδ hδ1 hα hα1 hk0 (hX.1.of_le (by norm_num))
    (ctxL1_radius_value hδ hδ1 hX hb) hb.2.2.2.2.1,?_⟩
  intro j
  exact ctxL1_zNorm_le_four hδ hδ1 hα hα1 hk0
    (GC3.pd_contDiffOn hu (hX.1.of_le (by norm_num)) j)
    (hb.2.2.2.2.1 j) (fun i => hb.2.2.2.2.2.1 i j)

/-- Graph node CTX-X1: the source radius
seminorm difference has the exact 30 k fourth delta-power coefficient. -/
theorem ctxX1_radiusSource_semi_difference {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1)) :
    let D := deltaJ t₀ δ
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    zSemi α D (fun p => radiusSource Λ X p-radiusSource Λ Y p) ≤
      ENNReal.ofReal (30*k^4*δ^(1-(α-1/2))*L) := by
  dsimp only
  have hsource := gtCt14L_sourceBounds hδ hδ1 hX hY
    (lower_order_bridge hδ hX hbX) (lower_order_bridge hδ hY hbY)
  have h := (c3xZ1_lipschitz t₀ δ α hδ hδ1 hα hα1 _
    ((gtCt14L_radiusSource_regular hX).sub (gtCt14L_radiusSource_regular hY))).1
  have hfirst : ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j (fun p => radiusSource Λ X p-radiusSource Λ Y p) p| ≤
      10*k^4*lambdaLow (deltaJ t₀ δ) (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2 := by
    intro j p hp
    cases j
    · exact (hsource p hp).2.2.2.2
    · exact (hsource p hp).2.2.2.1
  refine h.trans ((mul_le_mul' le_rfl (ctxL1_c1Semi_le hfirst)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Graph node CTX-X1: the first radius-source
difference has its exact 400 k fourth ell1 Z coefficient, from the
actual metric and exponential difference factors. -/
theorem ctxX1_radiusSource_first_difference {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1)) :
    let D := deltaJ t₀ δ
    let l := ellOne k α D X Y
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    let Z := (levelOneSize α D (deltaTriple X Y)).toReal
    ∀ j : Bool, zNorm α D (pd D j (fun p => radiusSource Λ X p-radiusSource Λ Y p)) ≤
      ENNReal.ofReal (400*k^4*l*(L+Z)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let l := ellOne k α D X Y
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let Z := (levelOneSize α D (deltaTriple X Y)).toReal
  let B := L+Z
  let IX := fun j p => pd D j X.1 p+X.1 p*pd D j X.2.1 p
  let IY := fun j p => pd D j Y.1 p+Y.1 p*pd D j Y.2.1 p
  have hk := hbX.1
  have hk0 : 0 ≤ k := by linarith
  have hL0 := gtCt14L_nonneg D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := add_nonneg hL0 hZ0
  have hl : 4*k ≤ l := by
    dsimp [l,ellOne]
    linarith [ENNReal.toReal_nonneg (a := levelOneSize α D X),ENNReal.toReal_nonneg (a := levelOneSize α D Y)]
  have hl0 : 0 ≤ l := (by positivity : 0 ≤ 4*k).trans hl
  have hl1 : 1 ≤ l := by linarith
  obtain ⟨hrX,hdrX⟩ := ctxX1_radius_base hδ hδ1 hα hα1 hX hbX
  obtain ⟨hrY,_hdrY⟩ := ctxX1_radius_base hδ hδ1 hα hα1 hY hbY
  have hbase := (ctxX1_base_factors hδ hα hα1 hX hY hbX hbY).1
  have hdw := (ctxX1_first_differences hδ hα1 hX hY).2
  obtain ⟨hdr,_,hdrfirst⟩ := ctxX1_metric_differences hδ hδ1 hα hα1 hX hY
  have hE := ctxL1_exp_zNorm hδ hδ1 hα hα1 hY hbY
  have hdE := ctxX1_exp_difference hδ hδ1 hα hα1 hX hY hbX hbY
  have hIX (j : Bool) : zNorm α D (IX j) ≤ ENNReal.ofReal (8*k*l) := by
    have hω : zNorm α D (pd D j X.2.1) ≤ ENNReal.ofReal l := (hbase j).2.1
    have hh := (zNorm_add α D _ _).trans (add_le_add (hdrX j)
      (zNorm_mul_bound (by positivity : 0 ≤ 4*k) hrX hω))
    refine hh.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hk0 (by linarith : 0 ≤ l-1)]
  have hdI (j : Bool) : zNorm α D (fun p => IX j p-IY j p) ≤ ENNReal.ofReal (8*l*B) := by
    have hω : zNorm α D (pd D j X.2.1) ≤ ENNReal.ofReal l := (hbase j).2.1
    have hdω : zNorm α D (fun p => pd D j X.2.1 p-pd D j Y.2.1 p) ≤ ENNReal.ofReal B := hdw j
    have hdr' : zNorm α D (fun p => X.1 p-Y.1 p) ≤ ENNReal.ofReal (4*L) := hdr
    have hp := zNorm_product_difference (by positivity : 0 ≤ 4*k) hl0
      (by positivity : 0 ≤ 4*L) hB0 hrY hω hdr' hdω
    have he : (fun p => IX j p-IY j p) =
        (fun p => (pd D j X.1 p-pd D j Y.1 p)+
          (X.1 p*pd D j X.2.1 p-Y.1 p*pd D j Y.2.1 p)) := by
      funext p
      dsimp [IX,IY]
      ring
    rw [he]
    have hdfirst : zNorm α D (fun p => pd D j X.1 p-pd D j Y.1 p) ≤ ENNReal.ofReal (4*L) := hdrfirst j
    refine ((zNorm_add α D _ _).trans (add_le_add hdfirst hp)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hLB : L ≤ B := by dsimp [B]; linarith
    have h1 : 4*L ≤ l*B := by nlinarith [mul_le_mul_of_nonneg_left hLB (by norm_num : (0:ℝ) ≤ 4),mul_nonneg (by linarith : 0 ≤ l-4) hB0]
    have h2 : 4*L*l ≤ 4*l*B := by
      nlinarith [mul_le_mul_of_nonneg_left hLB (by positivity : 0 ≤ 4*l)]
    have h3 : 4*k*B ≤ l*B := mul_le_mul_of_nonneg_right hl hB0
    nlinarith
  intro j
  have hprod := zNorm_product_difference (by positivity : 0 ≤ 4*k^2)
    (by positivity : 0 ≤ 8*k*l) (by positivity : 0 ≤ 16*k^2*L)
    (by positivity : 0 ≤ 8*l*B) hE (hIX j) hdE (hdI j)
  have hfull := zNorm_const_mul_bound (2*|Λ|) hprod
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have he : EqOn (pd D j (fun p => radiusSource Λ X p-radiusSource Λ Y p))
      (fun p => 2*|Λ| *(Real.exp (X.2.1 p)*IX j p-Real.exp (Y.2.1 p)*IY j p)) D := by
    intro p hp
    rw [pd_sub_eq hu (gtCt14L_radiusSource_regular hX) (gtCt14L_radiusSource_regular hY) j hp]
    dsimp only
    have hx : pd D j (radiusSource Λ X) p = 2*|Λ| *Real.exp (X.2.1 p)*IX j p := by
      cases j
      · exact gtCt14Uniqueness_radiusSourceDerivative hδ hX (0,1) hp
      · exact gtCt14Uniqueness_radiusSourceDerivative hδ hX (1,0) hp
    have hy : pd D j (radiusSource Λ Y) p = 2*|Λ| *Real.exp (Y.2.1 p)*IY j p := by
      cases j
      · exact gtCt14Uniqueness_radiusSourceDerivative hδ hY (0,1) hp
      · exact gtCt14Uniqueness_radiusSourceDerivative hδ hY (1,0) hp
    rw [hx,hy]
    ring
  rw [zNorm_congr he]
  refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  have hLB : L ≤ B := by dsimp [B]; linarith
  have hterm : 2*|Λ| *(16*k^2*L*(8*k*l)+4*k^2*(8*l*B)) ≤
      2*k*(16*k^2*B*(8*k*l)+4*k^2*(8*l*B)) := by
    gcongr
    exact hbX.2.1
  have h34 : k^3 ≤ k^4 := pow_le_pow_right₀ hk (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right h34 (by positivity : 0 ≤ 64*l*B)
  dsimp only [l,L,Z,B,D] at *
  nlinarith [mul_nonneg (by positivity : 0 ≤ k^4*l) hB0]

end CriticalCollapse.Ctx202
