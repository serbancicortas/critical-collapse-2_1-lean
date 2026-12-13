module

public import CriticalCollapse.Proofs.CextO2.ConeLapse

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP, tame product estimate:
products retain a fixed pairwise Holder exponent with the usual tame coefficient. -/
theorem holder_product_pair {f g : ℝ → ℝ} {x y F G C D β : ℝ}
    (hfx : |f x| ≤ F) (hgy : |g y| ≤ G)
    (hf : |f x-f y| ≤ C*|x-y|^β) (hg : |g x-g y| ≤ D*|x-y|^β)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    |f x*g x-f y*g y| ≤ (F*D+C*G)*|x-y|^β := by
  rw [show f x*g x-f y*g y=f x*(g x-g y)+(f x-f y)*g y by ring]
  calc |f x*(g x-g y)+(f x-f y)*g y|
      ≤ |f x| *|g x-g y|+|f x-f y| *|g y| := by
        simpa only [abs_mul] using abs_add_le (f x*(g x-g y)) ((f x-f y)*g y)
    _ ≤ F*(D*|x-y|^β)+(C*|x-y|^β)*G := by
      exact add_le_add (mul_le_mul hfx hg (abs_nonneg _) hF)
        ((mul_le_mul_of_nonneg_left hgy (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hf hG))
    _ = _ := by ring

/-- Graph node CTX-STRIP, bounded-interval exponent reduction
: pairwise alpha control yields beta control, with
exact diameter factor a^(alpha-beta). -/
theorem holder_pair_reduce {x y a α β C : ℝ} {f : ℝ → ℝ}
    (hxy : x ≠ y) (ha : |x-y| ≤ a) (hβα : β ≤ α) (hC : 0 ≤ C)
    (h : |f x-f y| ≤ C*|x-y|^α) :
    |f x-f y| ≤ (C*a^(α-β))*|x-y|^β := by
  have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have he : |x-y|^α = |x-y|^(α-β)*|x-y|^β := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  calc |f x-f y| ≤ C*|x-y|^α := h
    _ = (C*|x-y|^(α-β))*|x-y|^β := by rw [he]; ring
    _ ≤ _ := by gcongr

/-- Graph node CTX-STRIP, differentiated initial constraint
: omega'=v(phi')^2 implies the exact second
within-interval derivative formula, without a global differentiability premise. -/
theorem coneConstraint_second {v₀ v₁ : ℝ} {f w : ℝ → ℝ}
    (hv : v₀ < v₁) (hf : ContDiffOn ℝ 2 f (Icc v₀ v₁))
    (he : ∀ t ∈ Icc v₀ v₁, derivWithin w (Icc v₀ v₁) t =
      t*(derivWithin f (Icc v₀ v₁) t)^2) {t : ℝ} (ht : t ∈ Icc v₀ v₁) :
    iteratedDerivWithin 2 w (Icc v₀ v₁) t =
      (derivWithin f (Icc v₀ v₁) t)^2+
        2*t*derivWithin f (Icc v₀ v₁) t*iteratedDerivWithin 2 f (Icc v₀ v₁) t := by
  let I := Icc v₀ v₁
  have hI := uniqueDiffOn_Icc hv
  have hfd : ContDiffOn ℝ 1 (derivWithin f I) I := hf.derivWithin hI (by norm_num)
  have h2 : HasDerivWithinAt (derivWithin f I) (iteratedDerivWithin 2 f I t) I t := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      (hfd.differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hp := (hasDerivWithinAt_id t I).mul (h2.pow 2)
  have hh := (hp.congr (fun s hs => he s hs) (he t ht)).derivWithin (hI t ht)
  simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
  convert hh using 1
  simp only [Pi.pow_apply,id_eq,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
  ring

/-- Graph node CTX-STRIP, actual initial log-lapse Holder input
(GT-06): the source constraint and Y data control
the beta Holder seminorm of omega'' uniformly over all away cone edges.
The coefficient depends only on K,M,a,alpha,beta and the fixed separation delta. -/
theorem ctxStrip_coneLogLapseHolder {Λ R a α β K M δ v₀ v₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβα : β ≤ α) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδv : δ ≤ v₀) (hv : v₀ < v₁) (hvR : v₁ ≤ 2*R) (hva : v₁ ≤ a) :
    let P := M/4
    let H := ((((δ/2)^(-(1/2:ℝ))+4*(δ/2)^(-α))*M)/4*(1/2:ℝ)^α)*a^(α-β)
    let E := a^(1-β)
    holderSemi1 β (Icc v₀ v₁)
      (iteratedDerivWithin 2 (fun v => Real.log (Ω (0,v))) (Icc v₀ v₁)) ≤
      ENNReal.ofReal (K*(P*E)+(P*E)*K+2*((a*K)*H+(a*(P*E)+E*K)*P)) := by
  let I := Icc v₀ v₁
  let f := fun v => φ (0,v)
  let w := fun v => Real.log (Ω (0,v))
  let p := derivWithin f I
  let q := iteratedDerivWithin 2 f I
  let P := M/4
  let H₀ := ((((δ/2)^(-(1/2:ℝ))+4*(δ/2)^(-α))*M)/4*(1/2:ℝ)^α)
  let E := a^(1-β)
  have hI := uniqueDiffOn_Icc hv
  have hs := hdev.2.2.2.2.2.1
  have hv₀ : 0 < v₀ := hδ.trans_le hδv
  have hcone : ∀ v ∈ I, (0,v) ∈ D := fun v hv' =>
    hdev.2.2.2.2.1 ⟨rfl,hv₀.le.trans hv'.1,hv'.2.trans hvR⟩
  have hlow : ∀ v ∈ I, (0,v) ∈ lowerRegion a D := fun v hv' =>
    ⟨le_rfl,hv₀.le.trans hv'.1,hv'.2.trans hva,hcone v hv'⟩
  have hK : 0 < K := (hs.2.2.2.2.2.1 (0,v₀) (hcone _ ⟨le_rfl,hv.le⟩)).trans_le
    (hb.lapseUpper _ (hlow _ ⟨le_rfl,hv.le⟩))
  have ha : 0 < a := hv₀.trans (hv.trans_le hva)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hH : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have hω := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hf : ContDiffOn ℝ 2 f I := hs.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hfd : ContDiffOn ℝ 1 p I := hf.derivWithin hI (by norm_num)
  have hline (t : ℝ) : HasDerivWithinAt (fun v : ℝ => ((0,v) : ℝ × ℝ)) (0,1) I t := by
    simpa using ((hasDerivAt_const t 0).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hdf : ∀ t ∈ I, HasDerivWithinAt f (partialV D φ (0,t)) I t :=
    fun t ht => (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hcone t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hline t) hcone
  have hdw : ∀ t ∈ I, HasDerivWithinAt w (partialV D (fun p => Real.log (Ω p)) (0,t)) I t :=
    fun t ht => (hω.differentiableOn (by norm_num) _ (hcone t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hline t) hcone
  have ew : ∀ t ∈ I, derivWithin w I t = t*(p t)^2 := by
    intro t ht
    rw [(hdw t ht).derivWithin (hI t ht),ctxPersP1_coneLogLapse hdev
      ⟨hv₀.le.trans ht.1,ht.2.trans hvR⟩,← (hdf t ht).derivWithin (hI t ht)]
  have hpabs : ∀ t ∈ I, |p t| ≤ K := by
    intro t ht
    change |derivWithin f I t| ≤ K
    rw [(hdf t ht).derivWithin (hI t ht)]
    have hh := hb.scalar _ (hlow t ht)
    linarith [abs_nonneg (partialU D φ (0,t))]
  obtain ⟨hqSup,hqHolder⟩ := ctxStrip_coneScalarEdge hdev hd hNorm hα0 hα1 hM hδ hδv hv hvR
  change holderSemi1 α I q ≤ ENNReal.ofReal H₀ at hqHolder
  have hqabs : ∀ t ∈ I, |q t| ≤ P := by
    intro t ht
    apply (ENNReal.ofReal_le_ofReal_iff hP).mp
    exact (le_iSup₂_of_le t ht le_rfl).trans hqSup
  have hplip : ∀ x ∈ I, ∀ y ∈ I, |p x-p y| ≤ P*|x-y| := by
    intro x hx y hy
    have hp' : ∀ t ∈ I, HasDerivWithinAt p (q t) I t := by
      intro t ht
      simpa only [p,q,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
        (hfd.differentiableOn (by norm_num) _ ht).hasDerivWithinAt
    simpa only [Real.norm_eq_abs] using
      (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le hp'
        (fun t ht => by simpa only [Real.norm_eq_abs] using hqabs t ht) hy hx
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy hxy
  have hdiam : |x-y| ≤ a := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩
  have hxb : |x| ≤ a := by rw [abs_of_pos (hv₀.trans_le hx.1)]; exact hx.2.trans hva
  have hyb : |y| ≤ a := by rw [abs_of_pos (hv₀.trans_le hy.1)]; exact hy.2.trans hva
  have hid : |x-y| ≤ E*|x-y|^β := by
    have hh := holder_pair_reduce (f := id) (α := 1) hxy hdiam (hβα.trans hα1) zero_le_one
      (by simp only [id_eq,Real.rpow_one,one_mul]; exact le_rfl)
    simpa only [id_eq,one_mul] using hh
  have hpH : |p x-p y| ≤ (P*E)*|x-y|^β := by
    simpa only [Real.rpow_one] using
      holder_pair_reduce hxy hdiam (hβα.trans hα1) hP (by simpa only [Real.rpow_one] using hplip x hx y hy)
  have hqH : |q x-q y| ≤ (H₀*a^(α-β))*|x-y|^β := by
    apply holder_pair_reduce hxy hdiam hβα hH
    have hsemi : ENNReal.ofReal (|q x-q y| / |x-y|^α) ≤ ENNReal.ofReal H₀ :=
      (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup (fun _ : x ≠ y => ENNReal.ofReal (|q x-q y| / |x-y|^α)) hxy))).trans hqHolder
    have hh := (ENNReal.ofReal_le_ofReal_iff hH).mp hsemi
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α)).mp hh
  have hpp := holder_product_pair (f := p) (g := p) (x := x) (y := y) (hpabs x hx) (hpabs y hy) hpH hpH hK.le hK.le
  have hvp := holder_product_pair (f := id) (g := p) (x := x) (y := y) hxb (hpabs y hy) hid hpH ha.le hK.le
  have hvpq := holder_product_pair (f := fun t => t*p t) (g := q) (x := x) (y := y)
    (by simpa only [abs_mul] using mul_le_mul hxb (hpabs x hx) (abs_nonneg _) ha.le)
    (hqabs y hy) (by simpa only [id_eq] using hvp) hqH (mul_nonneg ha.le hK.le) hP
  have ex := coneConstraint_second hv hf ew hx
  have ey := coneConstraint_second hv hf ew hy
  change |iteratedDerivWithin 2 w I x-iteratedDerivWithin 2 w I y| ≤ _
  rw [ex,ey]
  change |p x^2+2*x*p x*q x-(p y^2+2*y*p y*q y)| ≤ _
  rw [show p x^2+2*x*p x*q x-(p y^2+2*y*p y*q y)=
      (p x*p x-p y*p y)+2*((x*p x)*q x-(y*p y)*q y) by ring]
  calc |(p x*p x-p y*p y)+2*((x*p x)*q x-(y*p y)*q y)|
      ≤ |p x*p x-p y*p y|+2*|(x*p x)*q x-(y*p y)*q y| := by
        simpa only [abs_mul,show |(2:ℝ)|=2 by norm_num] using
          abs_add_le (p x*p x-p y*p y) (2*((x*p x)*q x-(y*p y)*q y))
    _ ≤ (K*(P*E)+(P*E)*K)*|x-y|^β+
        2*((a*K)*(H₀*a^(α-β))+(a*(P*E)+E*K)*P)*|x-y|^β := by
          have hh := add_le_add hpp (mul_le_mul_of_nonneg_left hvpq (by norm_num : (0:ℝ) ≤ 2))
          simpa only [id_eq,mul_assoc] using hh
    _ = _ := by dsimp only [P,H₀,E]; ring

end CriticalCollapse.CextO2
