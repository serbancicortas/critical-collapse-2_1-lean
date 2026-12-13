module

public import CriticalCollapse.Proofs.Ctx202.DifferenceFactors

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/--: the source ell1, expressed through the finite
level-one sizes of the two C3 x C2 x C2 solutions. -/
noncomputable def ellOne (k α : ℝ) (D : Set (ℝ × ℝ)) (X Y : Triple) : ℝ :=
  4*k+(levelOneSize α D X).toReal+(levelOneSize α D Y).toReal

/-- Graph node CTX-X1: the exact algebraic
product-difference estimate in the source Z norm. -/
theorem zNorm_product_difference {α a b da db : ℝ} {D : Set (ℝ × ℝ)}
    {f g f' g' : ℝ × ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hda : 0 ≤ da) (hdb : 0 ≤ db)
    (hf' : zNorm α D f' ≤ ENNReal.ofReal a)
    (hg : zNorm α D g ≤ ENNReal.ofReal b)
    (hdf : zNorm α D (fun p => f p-f' p) ≤ ENNReal.ofReal da)
    (hdg : zNorm α D (fun p => g p-g' p) ≤ ENNReal.ofReal db) :
    zNorm α D (fun p => f p*g p-f' p*g' p) ≤ ENNReal.ofReal (da*b+a*db) := by
  have he : (fun p => f p*g p-f' p*g' p) =
      (fun p => (f p-f' p)*g p+f' p*(g p-g' p)) := by funext p; ring
  rw [he]
  exact ((zNorm_add α D _ _).trans (add_le_add
    (zNorm_mul_bound hda hdf hg) (zNorm_mul_bound ha hf' hdg))).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Graph node CTX-X1: every first scalar or
log-lapse factor is bounded by ell1, and every first radius-factor partial
by 3 ell1, derived from the actual two solution sizes. -/
theorem ctxX1_base_factors {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1)) :
    let D := deltaJ t₀ δ
    let l := ellOne k α D X Y
    (∀ j, zNorm α D (pd D j X.2.2) ≤ ENNReal.ofReal l ∧
      zNorm α D (pd D j X.2.1) ≤ ENNReal.ofReal l ∧
      zNorm α D (pd D j (loc4R t₀ δ X.1)) ≤ ENNReal.ofReal (3*l)) ∧
    (∀ j, zNorm α D (pd D j Y.2.2) ≤ ENNReal.ofReal l ∧
      zNorm α D (pd D j Y.2.1) ≤ ENNReal.ofReal l ∧
      zNorm α D (pd D j (loc4R t₀ δ Y.1)) ≤ ENNReal.ofReal (3*l)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let l := ellOne k α D X Y
  let zx := (levelOneSize α D X).toReal
  let zy := (levelOneSize α D Y).toReal
  have hk0 : 0 ≤ k := by linarith [hbX.1]
  have hzx0 : 0 ≤ zx := ENNReal.toReal_nonneg
  have hzy0 : 0 ≤ zy := ENNReal.toReal_nonneg
  have hzx : levelOneSize α D X ≤ ENNReal.ofReal zx :=
    le_of_eq (ENNReal.ofReal_toReal (ctxL1_finite hδ hα1 hX).ne).symm
  have hzy : levelOneSize α D Y ≤ ENNReal.ofReal zy :=
    le_of_eq (ENNReal.ofReal_toReal (ctxL1_finite hδ hα1 hY).ne).symm
  have bound {H : ℝ → ℝ} {V : Triple} {z : ℝ}
      (hV : V ∈ classUJ Λ H t₀ δ)
      (hb : LowerOrderSizeBound Λ k D (fun p => Real.exp (V.2.1 p)) V.1 V.2.2 (loc4R t₀ δ V.1))
      (hz : levelOneSize α D V ≤ ENNReal.ofReal z) (hz0 : 0 ≤ z) (hzl : k+z ≤ l) :
      ∀ j, zNorm α D (pd D j V.2.2) ≤ ENNReal.ofReal l ∧
        zNorm α D (pd D j V.2.1) ≤ ENNReal.ofReal l ∧
        zNorm α D (pd D j (loc4R t₀ δ V.1)) ≤ ENNReal.ofReal (3*l) := by
    obtain ⟨hφ,hω⟩ := ctxL1_scalarLapse_zNorm hb hz
    have hR := (ctxL1_firstFactor_zSemi hδ hα hα1 hV hz).2.2
    have hR0 := ctxL1_avgRadius_first hδ (hV.1.of_le (by norm_num)) hb.2.2.2.2.2.1
    intro j
    have hsum : ENNReal.ofReal k+ENNReal.ofReal z=ENNReal.ofReal (k+z) :=
      (ENNReal.ofReal_add hk0 hz0).symm
    refine ⟨(hφ j).trans (by rw [hsum]; exact ENNReal.ofReal_le_ofReal hzl),
      (hω j).trans (by rw [hsum]; exact ENNReal.ofReal_le_ofReal hzl),?_⟩
    refine (add_le_add (supNorm_le_ofReal (hR0 j)) (hR j)).trans ?_
    rw [← ENNReal.ofReal_add hk0 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨bound hX hbX hzx hzx0 (by dsimp [l,ellOne]; linarith),
    bound hY hbY hzy hzy0 (by dsimp [l,ellOne]; linarith)⟩

/-- Graph node CTX-X1: the actual scalar-source
difference has the source Z bound 400 k squared ell1 squared times
(Lambda_low + Z1(Delta X)), with no separate factor hypotheses. -/
theorem ctxX1_scalarSource_difference {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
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
    zNorm α D (fun p => scalarSource t₀ δ X p-scalarSource t₀ δ Y p) ≤
      ENNReal.ofReal (400*k^2*l^2*(L+Z)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let l := ellOne k α D X Y
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let Z := (levelOneSize α D (deltaTriple X Y)).toReal
  let B := L+Z
  let QX := fun p => (loc4R t₀ δ X.1 p)⁻¹
  let QY := fun p => (loc4R t₀ δ Y.1 p)⁻¹
  let WX := fun p => pd D false (loc4R t₀ δ X.1) p*pd D false X.2.2 p-
    pd D true (loc4R t₀ δ X.1) p*pd D true X.2.2 p
  let WY := fun p => pd D false (loc4R t₀ δ Y.1) p*pd D false Y.2.2 p-
    pd D true (loc4R t₀ δ Y.1) p*pd D true Y.2.2 p
  have hk := hbX.1
  have hk0 : 0 ≤ k := by linarith
  have hL0 := gtCt14L_nonneg D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := add_nonneg hL0 hZ0
  have hl : 4*k ≤ l := by
    dsimp [l,ellOne]
    linarith [ENNReal.toReal_nonneg (a := levelOneSize α D X),
      ENNReal.toReal_nonneg (a := levelOneSize α D Y)]
  have hl0 : 0 ≤ l := (by positivity : 0 ≤ 4*k).trans hl
  obtain ⟨hbaseX,hbaseY⟩ := ctxX1_base_factors hδ hα hα1 hX hY hbX hbY
  have hdeltaφ := (ctxX1_first_differences hδ hα1 hX hY).1
  have hdeltaR := ctxX1_radiusFactor_first_difference hδ hα hα1 hX hY
  have hQX := ctxL1_quotient_zNorm hδ hδ1 hα hα1 hX hbX
  have hQY := ctxL1_quotient_zNorm hδ hδ1 hα hα1 hY hbY
  have hR := ctxX1_radiusFactor_difference hδ hδ1 hα hα1 hX hY
  have hQ : zNorm α D (fun p => QX p-QY p) ≤ ENNReal.ofReal (64*k^2*L) := by
    have hprod := zNorm_mul_bound (by positivity : 0 ≤ 4*k) hQX hQY
    have hprod2 := zNorm_mul_bound (by positivity : 0 ≤ 4*k*(4*k)) hprod hR
    have he : EqOn (fun p => QX p-QY p)
        (fun p => -(QX p*QY p*(loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p))) D := by
      intro p hp
      have hx := (ctxRepr_radiusFactor hδ hX).2.2 p hp
      have hy := (ctxRepr_radiusFactor hδ hY).2.2 p hp
      dsimp [QX,QY]
      field_simp [hx.ne',hy.ne']
      ring
    rw [zNorm_congr he,zNorm_neg]
    convert hprod2 using 1
    congr 1
    ring
  have hW : zNorm α D WX ≤ ENNReal.ofReal (6*l^2) := by
    have prod (j : Bool) := zNorm_mul_bound (by positivity : 0 ≤ 3*l)
      (hbaseX j).2.2 (hbaseX j).1
    refine ((zNorm_sub α D _ _).trans (add_le_add (prod false) (prod true))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [l,D]
    ring_nf
    exact le_rfl
  have hWd : zNorm α D (fun p => WX p-WY p) ≤ ENNReal.ofReal (12*l*B) := by
    have prod (j : Bool) : zNorm α D
        (fun p => pd D j (loc4R t₀ δ X.1) p*pd D j X.2.2 p-
          pd D j (loc4R t₀ δ Y.1) p*pd D j Y.2.2 p) ≤ ENNReal.ofReal (6*l*B) := by
      have hh := zNorm_product_difference (by positivity : 0 ≤ 3*l) hl0
        (by positivity : 0 ≤ L+3*Z) hB0 (hbaseY j).2.2 (hbaseX j).1
        (hdeltaR j) (hdeltaφ j)
      refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [B]
      nlinarith [mul_nonneg hl0 hL0]
    have he : (fun p => WX p-WY p) =
        (fun p => (pd D false (loc4R t₀ δ X.1) p*pd D false X.2.2 p-
          pd D false (loc4R t₀ δ Y.1) p*pd D false Y.2.2 p)-
        (pd D true (loc4R t₀ δ X.1) p*pd D true X.2.2 p-
          pd D true (loc4R t₀ δ Y.1) p*pd D true Y.2.2 p)) := by
      funext p
      dsimp [WX,WY]
      ring
    rw [he]
    refine ((zNorm_sub α D _ _).trans (add_le_add (prod false) (prod true))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [l,D]
    ring_nf
    exact le_rfl
  have hN := zNorm_product_difference (by positivity : 0 ≤ 4*k) (by positivity : 0 ≤ 6*l^2)
    (by positivity : 0 ≤ 64*k^2*L) (by positivity : 0 ≤ 12*l*B) hQY hW hQ hWd
  have he : (fun p => scalarSource t₀ δ X p-scalarSource t₀ δ Y p) =
      (fun p => QX p*WX p-QY p*WY p) := by
    funext p
    dsimp [scalarSource,QX,QY,WX,WY,pd]
    ring
  rw [he]
  refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
  have hkl : 4 ≤ k*l := by nlinarith [mul_le_mul_of_nonneg_left hl hk0]
  have hquad : 48*k*l ≤ 12*k^2*l^2 := by nlinarith [sq_nonneg (k*l-4)]
  have hquadB := mul_le_mul_of_nonneg_right hquad hB0
  have hLB : L ≤ B := by dsimp [B]; linarith
  have hfirst := mul_le_mul_of_nonneg_left hLB (by positivity : 0 ≤ 384*k^2*l^2)
  dsimp [B] at *
  nlinarith [mul_nonneg (by positivity : 0 ≤ k^2*l^2) (add_nonneg hL0 hZ0)]

end CriticalCollapse.Ctx202
