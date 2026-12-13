module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap
public import CriticalCollapse.Proofs.J0c.SecondJet
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull J0c NCData RiEps
open scoped Function

set_option autoImplicit false

private theorem secondJets_sub_scaled {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (k A : ℝ) {p : ℝ × ℝ} (hp : p ∈ D)
    (h0 : f p = A + k*g p)
    (hU : partialU D f p = k*partialU D g p)
    (hV : partialV D f p = k*partialV D g p)
    (hUU : partialU D (partialU D f) p = k*partialU D (partialU D g) p)
    (hUV : partialU D (partialV D f) p = k*partialU D (partialV D g) p)
    (hVV : partialV D (partialV D f) p = k*partialV D (partialV D g) p)
    (i j : ℕ) (hij : i+j ≤ 2) :
    ((partialU D)^[i] ((partialV D)^[j] (fun q => f q - (A+k*g q)))) p = 0 := by
  let F := fun q => f q - (A+k*g q)
  have linear {x y : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ D)
      (hx : DifferentiableWithinAt ℝ x D q) (hy : DifferentiableWithinAt ℝ y D q) (B : ℝ) :
      fderivWithin ℝ (fun t => x t - (B+k*y t)) D q =
        fderivWithin ℝ x D q - k • fderivWithin ℝ y D q := by
    rw [fderivWithin_fun_sub (hD q hq) hx ((hy.const_mul k).const_add B),
      fderivWithin_const_add, fderivWithin_const_mul (hD q hq) hy]
  have hLinU : EqOn (partialU D F) (fun q => partialU D f q - k*partialU D g q) D := by
    intro q hq
    simp only [partialU, F, linear hq (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq) A, sub_apply,
      smul_apply, smul_eq_mul]
  have hLinV : EqOn (partialV D F) (fun q => partialV D f q - k*partialV D g q) D := by
    intro q hq
    simp only [partialV, F, linear hq (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq) A, sub_apply,
      smul_apply, smul_eq_mul]
  have second (s : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)) (e : ℝ × ℝ)
      (hs : ∀ x q, s x q = fderivWithin ℝ x D q e)
      (x y z : ℝ × ℝ → ℝ) (hx : DifferentiableWithinAt ℝ x D p)
      (hy : DifferentiableWithinAt ℝ y D p)
      (h : EqOn z (fun q => x q-k*y q) D) : s z p = s x p-k*s y p := by
    simp only [hs, fderivWithin_congr h (h hp)]
    have H := linear hp hx hy 0
    simp only [zero_add] at H
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
  have dUf := differentiableWithinAt_partialU hf hD hp
  have dUg := differentiableWithinAt_partialU hg hD hp
  have dVf := differentiableWithinAt_partialV hf hD hp
  have dVg := differentiableWithinAt_partialV hg hD hp
  change ((partialU D)^[i] ((partialV D)^[j] F)) p = 0
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  · exact sub_eq_zero.mpr h0
  · rw [hLinV hp]
    exact sub_eq_zero.mpr hV
  · rw [second (partialV D) (0,1) (by intros; rfl) _ _ _ dVf dVg hLinV, hVV, sub_self]
  · rw [hLinU hp]
    exact sub_eq_zero.mpr hU
  · rw [second (partialU D) (1,0) (by intros; rfl) _ _ _ dVf dVg hLinV, hUV, sub_self]
  · omega
  · rw [second (partialU D) (1,0) (by intros; rfl) _ _ _ dUf dUg hLinU, hUU, sub_self]
  · omega
  · omega

private def regularCentre {D : Set (ℝ × ℝ)} {Λ a b h : ℝ} {O r f : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D O r f)
    (hd : HasCenterData D g O r f)
    (hab : a < b) (hb : b < 0) (hh : 0 < h)
    (htube : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s,s+t) ∈ D) : RegularCentre where
  D := D
  a := a
  b := b
  h := h
  Λ := Λ
  radius := r
  scalar := f
  lapse := O
  hab := hab
  hb := hb
  hh := hh
  unique := hs.2.1
  radiusC2 := hs.2.2.2.1.of_le (by norm_num)
  scalarC2 := hs.2.2.2.2.1.of_le (by norm_num)
  segment := htube
  radiusZero := fun s hmem =>
    (hd.1 (s,s) (by simpa using htube s hmem 0 ⟨le_rfl,hh.le⟩)).2.mpr rfl
  radiusV := fun s hmem =>
    (hd.2 (s,s) (by simpa using htube s hmem 0 ⟨le_rfl,hh.le⟩) rfl).1
  waveScalar := fun p hp => (hs.2.2.2.2.2.2 p hp).1
  waveRadius := fun p hp => (hs.2.2.2.2.2.2 p hp).2.1

private theorem logGamma_centreJets (C : RegularCentre)
    (hs : IsDoubleNullSolution 3 C.Λ C.D C.lapse C.radius C.scalar)
    (hd : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    (hRv : ∀ p ∈ C.D, 0 < partialV C.D C.radius p) :
    let g := fun q => Real.log (Model2.renormLapse C.D C.lapse C.radius q)
    ContDiffOn ℝ 2 g C.D ∧
    ∀ s ∈ Icc C.a C.b,
      g (s,s) = Real.log 2 ∧
      partialU C.D g (s,s) = 0 ∧ partialV C.D g (s,s) = 0 ∧
      partialU C.D (partialU C.D g) (s,s) = (partialV C.D C.scalar (s,s))^2 ∧
      partialU C.D (partialV C.D g) (s,s) = -(partialV C.D C.scalar (s,s))^2 ∧
      partialV C.D (partialV C.D g) (s,s) = (partialV C.D C.scalar (s,s))^2 := by
  intro g
  have hrV : ContDiffOn ℝ 2 (partialV C.D C.radius) C.D :=
    contDiffOn_partialV (hs.2.2.2.1.of_le (by norm_num)) C.unique
  have hΓ : ContDiffOn ℝ 2 (Model2.renormLapse C.D C.lapse C.radius) C.D :=
    (hs.2.2.1.of_le (by norm_num)).div hrV (fun p hp => (hRv p hp).ne')
  have hg : ContDiffOn ℝ 2 g C.D := hΓ.log (fun p hp =>
    div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' (hRv p hp).ne')
  refine ⟨hg, ?_⟩
  have h0 (s : ℝ) (hmem : s ∈ Icc C.a C.b) : g (s,s) = Real.log 2 := by
    dsimp only [g, Model2.renormLapse]
    rw [hd s hmem, C.radiusV s hmem]
    norm_num
  let k := fun p => (partialV C.D C.scalar p)^2 / partialV C.D C.radius p
  have heq : EqOn (partialV C.D g) (fun p => C.radius p*k p) C.D := by
    intro p hp
    simpa only [g, k, mul_div_assoc] using Ident.pDvLogGamma_fst hs hp (hRv p hp).ne'
  have hV (s : ℝ) (hmem : s ∈ Icc C.a C.b) : partialV C.D g (s,s) = 0 := by
    rw [heq (C.diagonal hmem)]
    exact mul_eq_zero_of_left (C.radiusZero s hmem) _
  have hU (s : ℝ) (hmem : s ∈ Icc C.a C.b) : partialU C.D g (s,s) = 0 := by
    have htrace := hasDerivWithinAt_diagonal (hg.differentiableOn (by norm_num) _ (C.diagonal hmem))
      (fun t ht => C.diagonal ht)
    have hc := (hasDerivWithinAt_const s (Icc C.a C.b) (Real.log 2)).congr h0 (h0 s hmem)
    have H := (uniqueDiffOn_Icc C.hab s hmem).eq_deriv _ htrace hc
    simpa only [hV s hmem, add_zero] using H
  intro s hmem
  have hp := C.diagonal hmem
  have hr := C.radiusC2.differentiableOn (by norm_num) (s,s) hp
  have hφV : ContDiffOn ℝ 1 (partialV C.D C.scalar) C.D :=
    contDiffOn_partialV C.scalarC2 C.unique
  have hk : DifferentiableWithinAt ℝ k C.D (s,s) :=
    ((hφV.pow 2).div (hrV.of_le (by norm_num)) (fun q hq => (hRv q hq).ne')).differentiableOn
      (by norm_num) _ hp
  have hUV : partialU C.D (partialV C.D g) (s,s) = -(partialV C.D C.scalar (s,s))^2 := by
    rw [partialU_congr heq hp, partialU_mul (C.unique _ hp) hr hk,
      rr63Dc2J0_radiusU C hmem, C.radiusZero s hmem, zero_mul, add_zero]
    dsimp only [k]
    rw [C.radiusV s hmem]
    ring
  have hVV : partialV C.D (partialV C.D g) (s,s) = (partialV C.D C.scalar (s,s))^2 := by
    rw [partialV_congr heq hp, partialV_mul (C.unique _ hp) hr hk,
      C.radiusZero s hmem, zero_mul, add_zero]
    dsimp only [k]
    rw [C.radiusV s hmem]
    ring
  have htrace := hasDerivWithinAt_diagonal (differentiableWithinAt_partialU hg C.unique hp)
    (fun t ht => C.diagonal ht)
  have hz := (hasDerivWithinAt_const s (Icc C.a C.b) 0).congr hU (hU s hmem)
  have H := (uniqueDiffOn_Icc C.hab s hmem).eq_deriv _ htrace hz
  rw [← partialU_partialV_comm hg C.unique hp (C.closureInterior hmem), hUV] at H
  exact ⟨h0 s hmem, hU s hmem, hV s hmem, by linarith, hUV, hVV⟩

/-- The regular-centre equations force the three difference fields to have zero
jets through order two on a common outward tube. -/
theorem regionIEpsilon_centreDifferenceJets {D : Set (ℝ × ℝ)} {Λ c ε a b h : ℝ}
    {O r f OE rE fE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r f) (hsE : IsDoubleNullSolution 3 Λ D OE rE fE)
    (hd : HasCenterData D (phiCenterLog c) O r f)
    (hdE : HasCenterData D (phiCenterLog (cEps c ε)) OE rE fE)
    (hab : a < b) (hb : b < 0) (hh : 0 < h)
    (htube : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s,s+t) ∈ D)
    (hRv : ∀ p ∈ D, 0 < partialV D r p)
    (hRvE : ∀ p ∈ D, 0 < partialV D rE p)
    (s : ℝ) (hmem : s ∈ Icc a b) (i j : ℕ) (hij : i+j ≤ 2) :
    let g := Model2.renormLapse D O r
    let gE := Model2.renormLapse D OE rE
    ((partialU D)^[i] ((partialV D)^[j] (scalarDifference f fE ε))) (s,s) = 0 ∧
    ((partialU D)^[i] ((partialV D)^[j] (radiusDifference r rE))) (s,s) = 0 ∧
    ((partialU D)^[i] ((partialV D)^[j] (logarithmicGammaDifference g gE ε))) (s,s) = 0 := by
  intro g gE
  let C := regularCentre hs hd hab hb hh htube
  let E := regularCentre hsE hdE hab hb hh htube
  have hp : (s,s) ∈ D := C.diagonal hmem
  have ht : EqOn E.trace (fun t => (1-ε)*C.trace t) (Icc a b) := by
    intro t htm
    have htd : (t,t) ∈ D := C.diagonal htm
    change fE (t,t) = (1-ε)*f (t,t)
    rw [(hdE.2 _ htd rfl).2.1, (hd.2 _ htd rfl).2.1]
    simp only [phiCenterLog, cEps]
    ring
  have hderiv {t : ℝ} (hmem' : t ∈ Icc a b) :
      DifferentiableWithinAt ℝ C.trace (Icc a b) t :=
    (hasDerivWithinAt_diagonal (C.scalarC2.differentiableOn (by norm_num) _ (C.diagonal hmem'))
      (fun _ hq => C.diagonal hq)).differentiableWithinAt
  have hs₁ : EqOn (derivWithin E.trace (Icc a b))
      (fun t => (1-ε)*derivWithin C.trace (Icc a b) t) (Icc a b) := by
    intro t htm
    rw [derivWithin_congr ht (ht htm),
      derivWithin_const_mul (1-ε) (hderiv htm)]
  have htrace₂ :
      DifferentiableWithinAt ℝ (derivWithin C.trace (Icc a b)) (Icc a b) s := by
    have hu := hasDerivWithinAt_diagonal
      (differentiableWithinAt_partialU C.scalarC2 C.unique (C.diagonal hmem))
      (fun _ ht' => C.diagonal ht')
    have hv := hasDerivWithinAt_diagonal
      (differentiableWithinAt_partialV C.scalarC2 C.unique (C.diagonal hmem))
      (fun _ ht' => C.diagonal ht')
    exact ((hu.add hv).congr (fun _ ht' => rr63Dc2J0_traceFirst C ht')
      (rr63Dc2J0_traceFirst C hmem)).differentiableWithinAt
  have hs₂ :
      derivWithin (derivWithin E.trace (Icc a b)) (Icc a b) s =
        (1-ε)*derivWithin (derivWithin C.trace (Icc a b)) (Icc a b) s := by
    rw [derivWithin_congr hs₁ (hs₁ hmem), derivWithin_const_mul (1-ε) htrace₂]
  obtain ⟨cu, cuv, cvv, cuu, fu, fv, fuv, fvv, fuu⟩ := rr63Dc2J0 C hmem
  obtain ⟨eu, euv, evv, euu, fEu, fEv, fEuv, fEvv, fEuu⟩ := rr63Dc2J0 E hmem
  have rv := C.radiusV s hmem
  have rEv := E.radiusV s hmem
  dsimp only [C, E, regularCentre] at cu cuv cvv cuu fu fv fuv fvv fuu eu euv evv euu fEu fEv fEuv fEvv fEuu rv rEv hs₁ hs₂
  have fScale : partialV D fE (s,s) = (1-ε)*partialV D f (s,s) := by
    rw [fEv, fv, hs₁ hmem]
    ring
  have f0 : fE (s,s) = (1-ε)*f (s,s) := ht hmem
  have r0 : rE (s,s) = r (s,s) := (E.radiusZero s hmem).trans (C.radiusZero s hmem).symm
  obtain ⟨hg, hgc⟩ := logGamma_centreJets C hs (fun t ht' =>
    (hd.2 _ (C.diagonal ht') rfl).2.2.2.2.1) hRv
  obtain ⟨hgE, hgEc⟩ := logGamma_centreJets E hsE (fun t ht' =>
    (hdE.2 _ (E.diagonal ht') rfl).2.2.2.2.1) hRvE
  obtain ⟨g0, gu, gv, guu, guv, gvv⟩ := hgc s hmem
  obtain ⟨gE0, gEu, gEv, gEuu, gEuv, gEvv⟩ := hgEc s hmem
  dsimp only [C, E, regularCentre] at hg hgE g0 gu gv guu guv gvv gE0 gEu gEv gEuu gEuv gEvv
  constructor
  · have H := secondJets_sub_scaled (f := fE) (g := f) hs.2.1 E.scalarC2 C.scalarC2 (1-ε) 0 hp
      (by rw [zero_add]; exact f0)
      (by rw [fEu, fu, hs₁ hmem]; ring) fScale
      (by rw [fEuu, fuu, hs₂]; ring) (by rw [fEuv, fuv, hs₂]; ring)
      (by rw [fEvv, fvv, hs₂]; ring) i j hij
    unfold scalarDifference
    simpa only [zero_add] using H
  constructor
  · have H := secondJets_sub_scaled (f := rE) (g := r) hs.2.1 E.radiusC2 C.radiusC2 1 0 hp
      (by simpa only [zero_add, one_mul] using r0)
      (by rw [eu, cu, one_mul])
      (by rw [rEv, rv, one_mul])
      (by rw [euu, cuu, mul_zero]) (by rw [euv, cuv, mul_zero])
      (by rw [evv, cvv, mul_zero]) i j hij
    unfold radiusDifference
    simpa only [zero_add, one_mul] using H
  · exact secondJets_sub_scaled hs.2.1 hgE hg ((1-ε)^2) (ε*(2-ε)*Real.log 2) hp
      (by rw [gE0, g0]; ring)
      (by rw [gEu, gu, mul_zero]) (by rw [gEv, gv, mul_zero])
      (by rw [gEuu, guu, fScale]; ring)
      (by rw [gEuv, guv, fScale]; ring)
      (by rw [gEvv, gvv, fScale]; ring)
      i j hij

end CriticalCollapse.Cond
