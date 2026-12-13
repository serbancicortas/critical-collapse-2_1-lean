module

public import CriticalCollapse.Proofs.RiiEps.FirstStripCompact
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set DoubleNull Elem

private theorem first_strip_uniqueDiff (n : ℕ) (hn : 4 ≤ n)
    {L uIn eps : ℝ} (hL : L < 0) (he : 0 < eps) (he1 : eps < 1)
    (hu : uIn < sourceConeCutoff eps) :
    UniqueDiffOn ℝ (firstStripSourceDomain n L uIn eps) := by
  let c := (1-eps)*b0c n
  let e := sourceConeCutoff eps
  let q := 1/(2*(n : ℝ))
  let s := (c^2+2)*q
  let K := (4 : ℝ)^(-2-1/(2*c^2))*|L|^(1/c^2)
  let f := fun u : ℝ => -(K^q)*(-u)^s
  let S := firstStripSourceDomain n L uIn eps
  have hc : 0 < c := mul_pos (sub_pos.mpr he1) (b0Par_c_pos n hn)
  have hc1 : c^2 ≤ 1 := by
    dsimp [c]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show (1-eps)^2 ≤ 1 by nlinarith)
      (sq_nonneg (b0c n))).trans (by simpa using (b0Par_c_sq_mem n hn).1.2.le)
  have he0 : e < 0 := uEps_neg he
  have hK : 0 < K := by dsimp [K]; positivity [abs_pos.mpr hL.ne]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ s := by dsimp [s,q]; positivity
  have hs1 : s ≤ 1 := by
    dsimp [s,q]
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hedge (u : ℝ) (hu0 : u < 0) : B0.b0Vchart n (vCurve c L u) = f u := by
    have hexp : 1+alphaC c/c^2 = c^2+2 := by
      unfold alphaC
      field_simp [hc.ne']; ring
    change -|vCurve c L u|^q = _
    unfold vCurve
    rw [hexp,abs_neg]
    have hp : 0 ≤ K*|u|^(c^2+2) := by positivity
    change -|K*|u|^(c^2+2)|^q = _
    rw [abs_of_nonneg hp,Real.mul_rpow hK.le (by positivity),
      ← Real.rpow_mul (abs_nonneg u),abs_of_neg hu0]
    simp only [f,s,neg_mul]
  have hconc : ConcaveOn ℝ (Icc uIn e) (fun u : ℝ => (-u)^s) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy p q hp hq hpq
    have hx0 : -x ∈ Ici (0 : ℝ) := neg_nonneg.mpr (hx.2.trans he0.le)
    have hy0 : -y ∈ Ici (0 : ℝ) := neg_nonneg.mpr (hy.2.trans he0.le)
    have h := (Real.concaveOn_rpow hs hs1).2 hx0 hy0 hp hq hpq
    simpa only [smul_eq_mul,mul_neg,← neg_add] using h
  have hconv : ConvexOn ℝ (Icc uIn e) f := by
    simpa only [f,Pi.neg_apply,smul_eq_mul,mul_neg,neg_mul] using
      hconc.neg.smul (Real.rpow_nonneg hK.le q)
  have hSet : S = {p : ℝ × ℝ | p.1 ∈ Icc uIn e ∧ f p.1 ≤ p.2} ∩ {p | p.2 ≤ f e} := by
    have htop : sourceStripEndpoint n L eps = f e := hedge e he0
    ext p
    constructor
    · intro hp
      exact ⟨⟨⟨hp.1,hp.2.1⟩,(hedge _ (hp.2.1.trans_lt he0)) ▸ hp.2.2.1⟩,
        htop ▸ hp.2.2.2⟩
    · rintro ⟨⟨hp,hlo⟩,hhi⟩
      exact ⟨hp.1,hp.2, (hedge _ (hp.2.trans_lt he0)).symm ▸ hlo,htop.symm ▸ hhi⟩
  have hcS : Convex ℝ S := by
    rw [hSet]
    exact hconv.convex_epigraph.inter (convex_halfSpace_le
      (ContinuousLinearMap.snd ℝ ℝ ℝ).isLinear (f e))
  have hcorner : (e,sourceStripEndpoint n L eps) ∈ S := ⟨hu.le,le_rfl,le_rfl,le_rfl⟩
  have hclosure := (first_strip_source_compact n hn hL he he1 hu).2 hcorner
  exact uniqueDiffOn_convex hcS (closure_nonempty_iff.mp ⟨_,hclosure⟩)

/-- RIIE1-BD (L.2585 and L.2614–2621): a physical solution covering the
closed first strip induces its canonical perturbed-chart solution. The
frozen first partials transform on the whole image, including the
matching curve and terminal corner. -/
theorem first_strip_reparam_from_coverage (n : ℕ) (hn : 4 ≤ n)
    {L uIn eps : ℝ} (hL : L < 0) (he : 0 < eps) (he1 : eps < 1)
    (hu : uIn < sourceConeCutoff eps)
    {D : Set (ℝ × ℝ)} {Omega r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D Omega r phi) :
    let S := firstStripSourceDomain n L uIn eps
    let a := B0.b0Vchart n (vCurve ((1-eps)*b0c n) L uIn)
    let b := sourceStripEndpoint n L eps
    let I := Icc a b
    let w := firstChartCoordinate n eps
    let wi := Function.invFunOn w I
    let J := firstChartFactor n eps
    let P := (fun p : ℝ × ℝ => (p.1,w p.2)) '' S
    let Oe := fun p : ℝ × ℝ => Omega (p.1,wi p.2)/J (wi p.2)
    let re := fun p : ℝ × ℝ => r (p.1,wi p.2)
    let phie := fun p : ℝ × ℝ => phi (p.1,wi p.2)
    S ⊆ D →
    IsDoubleNullSolution 3 L P Oe re phie ∧
    (∀ p ∈ S,
      Oe (p.1,w p.2)*J p.2 = Omega p ∧
      re (p.1,w p.2) = r p ∧ phie (p.1,w p.2) = phi p ∧
      partialU P re (p.1,w p.2) = partialU D r p ∧
      partialV P re (p.1,w p.2) = partialV D r p/J p.2 ∧
      partialU P phie (p.1,w p.2) = partialU D phi p ∧
      partialV P phie (p.1,w p.2) = partialV D phi p/J p.2) := by
  intro S a b I w wi J P Oe re phie hcover
  let uEnd := sourceConeCutoff eps
  let c := (1-eps)*b0c n
  have hc : 0 < c := mul_pos (sub_pos.mpr he1) (b0Par_c_pos n hn)
  have hEnd : uEnd < 0 := uEps_neg he
  have hcurve (u : ℝ) (hu : u < 0) : vCurve c L u < 0 := by
    unfold vCurve
    exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))
  have hn1 : 1 ≤ n := by omega
  have hedge := source_curve_strictMono hc hL
  have hab : a < b :=
    (B0.b0Vchart_lt_iff hn1 (hcurve uIn (hu.trans hEnd)) (hcurve uEnd hEnd)).2
      (hedge (hu.trans hEnd) hEnd hu)
  have hb : b < 0 := B0.b0Vchart_neg (hcurve uEnd hEnd)
  have hbox : S ⊆ Icc uIn uEnd ×ˢ I := by
    intro p hp
    have hp0 : p.1 < 0 := hp.2.1.trans_lt hEnd
    have hlo : a ≤ B0.b0Vchart n (vCurve c L p.1) :=
      (B0.b0Vchart_le_iff hn1 (hcurve uIn (hu.trans hEnd)) (hcurve _ hp0)).2
        (hedge.monotoneOn (hu.trans hEnd) hp0 hp.1)
    exact ⟨⟨hp.1,hp.2.1⟩,hlo.trans hp.2.2.1,hp.2.2.2⟩
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hJ (V : ℝ) (hV : V ∈ I) : 0 < J V := by
    have hcoef : 0 ≤ (2*(n : ℝ)-1)*eps*(2-eps) :=
      mul_nonneg (mul_nonneg (by linarith) he.le) (by linarith)
    exact mul_pos (by linarith)
      (Real.rpow_pos_of_pos (neg_pos.mpr (hV.2.trans_lt hb)) _)
  have hI := uniqueDiffOn_Icc hab
  have hw4 : ContDiffOn ℝ 4 w I := first_chart_coordinate_contDiffOn hb
  have hder (V : ℝ) (hV : V ∈ I) : derivWithin w I V = J V :=
    (first_chart_coordinate_hasDerivAt (hV.2.trans_lt hb)).hasDerivWithinAt.derivWithin
      (hI _ hV)
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos (m := 4)
    (I := I) ordConnected_Icc ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
    hw4 (by norm_num) (fun V hV => hder V hV ▸ hJ V hV)
  let K := Icc uIn uEnd
  have hid : IsIncrDiffeoOn 4 id id K K :=
    { ordConnected := ordConnected_Icc
      ordConnected' := ordConnected_Icc
      nontrivial := ⟨uIn,⟨le_rfl,hu.le⟩,uEnd,⟨hu.le,le_rfl⟩,hu.ne⟩
      mapsTo := fun _ hx => hx
      mapsTo_inv := fun _ hx => hx
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := fun _ _ _ _ hxy => hxy }
  have hrep : IsNullReparam 4 id id w wi K K I (w '' I) S P :=
    { hf := hid, hg := hd, sub := hbox, image := rfl }
  have hleft (V : ℝ) (hV : V ∈ I) : wi (w V) = V := hd.leftInvOn hV
  have hr (p : ℝ × ℝ) (hp : p ∈ S) : re (p.1,w p.2) = r p := by
    simp only [re,hleft _ (hbox hp).2,Prod.mk.eta]
  have hf (p : ℝ × ℝ) (hp : p ∈ S) : phie (p.1,w p.2) = phi p := by
    simp only [phie,hleft _ (hbox hp).2,Prod.mk.eta]
  have hO (p : ℝ × ℝ) (hp : p ∈ S) : Oe (p.1,w p.2) = Omega p/J p.2 := by
    simp only [Oe,hleft _ (hbox hp).2,Prod.mk.eta]
  have hId (u : ℝ) (huK : u ∈ K) : derivWithin id K u = 1 :=
    (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Icc hu _ huK)
  have hOcov (p : ℝ × ℝ) (hp : p ∈ S) :
      Oe (id p.1,w p.2) = Omega p/(derivWithin id K p.1 * derivWithin w I p.2) := by
    rw [hId _ (hbox hp).1,one_mul,hder _ (hbox hp).2]
    exact hO p hp
  have hS : UniqueDiffOn ℝ S := first_strip_uniqueDiff n hn hL he he1 hu
  refine ⟨(isDoubleNullSolution_reparam_iff hrep hr hf hOcov).mpr
    (Model2.isDoubleNullSolution_mono hsol hcover hS),?_⟩
  intro p hp
  have hpI := (hbox hp).2
  have hInv : derivWithin wi (w '' I) (w p.2) = (J p.2)⁻¹ := by
    have h := hd.derivWithin_inv_eq (by norm_num) (hd.mapsTo hpI)
    change derivWithin wi (w '' I) (w p.2) = (derivWithin w I (wi (w p.2)))⁻¹ at h
    rw [hleft _ hpI,hder _ hpI] at h
    exact h
  have transfer {f F : ℝ × ℝ → ℝ} (hreg : ContDiffOn ℝ 1 f D)
      (hF : ∀ q ∈ S, F (q.1,w q.2) = f q) :
      partialU P F (p.1,w p.2) = partialU D f p ∧
      partialV P F (p.1,w p.2) = partialV D f p/J p.2 := by
    have h := partials_r_of_reparam (k := 3) hrep (by norm_num) hS (hreg.mono hcover) hF hp
    have hd := hreg.differentiableOn (by norm_num) _ (hcover hp)
    simp only [id_eq] at h
    rw [hId _ (hbox hp).1,one_mul,Model2.partialU_subset hcover hS hp hd] at h
    rw [hInv,Model2.partialV_subset hcover hS hp hd,mul_comm (J p.2)⁻¹,← div_eq_mul_inv] at h
    exact h
  obtain ⟨hru,hrv⟩ := transfer (hsol.2.2.2.1.of_le (by norm_num)) hr
  obtain ⟨hpu,hpv⟩ := transfer (hsol.2.2.2.2.1.of_le (by norm_num)) hf
  exact ⟨by rw [hO p hp,div_mul_cancel₀ _ (hJ _ hpI).ne'],hr p hp,hf p hp,hru,hrv,hpu,hpv⟩

end CriticalCollapse.RiiEps
