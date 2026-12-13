module

public import CriticalCollapse.Proofs.RiiEps.FirstStripUniformLog
public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiLower
public import CriticalCollapse.Proofs.RiiEps.FirstStripGammaDifference
public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiIdentities
public import CriticalCollapse.Proofs.RiiEps.FirstPhysicalChart

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph node RIIE1-BD (L.2616–2621 and review C-AQ), algebraic
assembly of all paired Bondi polynomials from the primary rows,
with a uniform logarithmic bound as supplied by O2-BOOT and RR-P. The second
scalar difference enters only at its sharp weight. The coefficient is
chosen before the paired fields, their labels, and epsilon. -/
theorem first_strip_bondi_pair_bounds_of_log_bound (n : ℕ) (L eta C Kw M : ℝ)
    (hn : 4 ≤ n) (hC : 1 ≤ C) (hKw : 1 ≤ Kw)
    (heta : 0 ≤ eta) (heta1 : eta ≤ 1/100) :
    let a := 1-1/(2*(n : ℝ))
    let alpha := a*(a+1)
    ∃ K > 0, ∀ U W eps gE g rE r pE p qE q bE b NE N rvE rv pvE pv : ℝ,
      0 < U → U ≤ 1 → 0 < W → W ≤ 1 → W ≤ Kw*U^((a+2)/(2*(n : ℝ))) →
      0 ≤ eps → eps ≤ 1 →
      |gE| ≤ C*U^(-(2 : ℝ)) → |g| ≤ C*U^(-(2 : ℝ)) →
      U/C ≤ rE → U/C ≤ r → |rE| ≤ C*U → |r| ≤ C*U →
      |pE| ≤ C*(U^(-(1 : ℝ))+W^((n : ℝ)-1)*U^(-a-5/2)) →
      |p| ≤ C*(U^(-(1 : ℝ))+W^((n : ℝ)-1)*U^(-a-5/2)) →
      |q| ≤ C*(U^(-(2 : ℝ))+W*U^(-(13/2 : ℝ))) →
      |bE| ≤ C → |b| ≤ C → |N| ≤ C*U^(-(1 : ℝ)) →
      |gE-g| ≤ C*eps*U^(-2-eta) →
      |rE-r| ≤ C*eps*U^(a+2-eta) →
      |bE-b| ≤ C*eps*U^(2-eta) →
      |NE-(1-eps)*N| ≤ C*eps*U^(1-alpha-eta) →
      |qE-(1-eps)*q| ≤ C*eps*(U^(-2-eta)+W*U^(-(25/4 : ℝ))) →
      0 < rvE → U^(a+2)/C ≤ rv →
      pE = pvE/rvE → p = pv/rv →
      |Real.log (rvE/rv)| ≤ M → |Real.log (rvE/rv)| ≤ C*eps*U^(-eta) →
      |pvE-(1-eps)*pv| ≤ C*eps*U^(-eta)*(U^(a+1)+W^((n : ℝ)-1-eta)*U^(-(1/2) : ℝ)) →
      |gE-g| ≤ K*eps*(U^(-2-eta)+W*U^(-(10 : ℝ))) ∧
      |gE*rE*pE^2-g*r*p^2| ≤ K*eps*(U^(-3-eta)+W*U^(-(10 : ℝ))) ∧
      |gE*(rE^2*pE^4+pE^2+2*rE*pE*qE)-g*(r^2*p^4+p^2+2*r*p*q)| ≤
        K*eps*(U^(-4-eta)+W*U^(-(10 : ℝ))) ∧
      |bE-b| ≤ K*eps*U^(2-eta) ∧
      |(-L*gE*rE)-(-L*g*r)| ≤ K*eps*(U^(-1-eta)+W*U^(-(10 : ℝ))) ∧
      |(-L*(gE+gE*rE^2*pE^2))-(-L*(g+g*r^2*p^2))| ≤
        K*eps*(U^(-2-eta)+W*U^(-(10 : ℝ))) ∧
      |pE-(1-eps)*p| ≤ K*eps*(U^(-1-eta)+W*U^(-(10 : ℝ))) ∧
      |qE-(1-eps)*q| ≤ K*eps*(U^(-2-eta)+W*U^(-(10 : ℝ))) ∧
      |NE-(1-eps)*N| ≤ K*eps*U^(1-alpha-eta) ∧
      |(bE*pE*rE⁻¹/4-NE*rE⁻¹/2)-(1-eps)*(b*p*r⁻¹/4-N*r⁻¹/2)| ≤
        K*eps*(U^(-2-eta)+W*U^(-(10 : ℝ))) := by
  intro a alpha
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : a ≤ 1 := sub_le_self _ (by positivity)
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hAlpha : alpha ≤ 2 := by
    exact (mul_le_mul ha1 (show a+1 ≤ 2 by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
  let D := (2*(Real.exp M+1))*C^2
  have hCD : C ≤ D := by
    have hE : 1 ≤ 2*(Real.exp M+1) := by linarith [Real.exp_pos M]
    have hCsq : C ≤ C^2 := by nlinarith only [mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ C-1 by linarith)]
    exact hCsq.trans (le_mul_of_one_le_left (sq_nonneg C) hE)
  have hD : 1 ≤ D := hC.trans hCD
  let G := D*Kw^((n : ℝ)+2)
  let k1 := 18*D^4
  let k2 := 132*G^7+60*G^3+168*G^4
  let k3 := 2* |L| *D^2
  let k4 := 3* |L| *(D+7*D^5)
  let k5 := 3*((2*D^3+D^5)/4+(D^2+D^4)/2)
  let K := D+k1+k2+k3+k4+k5
  have hD0 : 0 < D := by linarith
  have hk1 : 0 ≤ k1 := by dsimp only [k1]; positivity
  have hk2 : 0 ≤ k2 := by dsimp only [k2,G]; positivity
  have hk3 : 0 ≤ k3 := by dsimp only [k3]; positivity
  have hk4 : 0 ≤ k4 := by dsimp only [k4]; positivity
  have hk5 : 0 ≤ k5 := by dsimp only [k5]; positivity
  have hDK : D ≤ K := by dsimp only [K]; linarith only [hk1,hk2,hk3,hk4,hk5]
  refine ⟨K,hD0.trans_le hDK,?_⟩
  intro U W eps gE g rE r pE p qE q bE b NE N rvE rv pvE pv hU hU1 hW hW1 hwid
    he0 he1 hgE hg hrE0 hr0 hrE hr hpE hp hq hbE hb hN hdg hdr hdb hdN hdq hrvE hrv
    hpEqE hpEq hlog0 hlog hPV
  have widen {x y : ℝ} (h : x ≤ C*y) (hy : 0 ≤ y) : x ≤ D*y :=
    h.trans (mul_le_mul_of_nonneg_right hCD hy)
  have widenE {x y : ℝ} (h : x ≤ C*eps*y) (hy : 0 ≤ y) : x ≤ D*eps*y :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD he0) hy)
  have scale {x k b c : ℝ} (h : x ≤ k*eps*b) (hk : k ≤ K) (hb : 0 ≤ b)
      (hbc : b ≤ c) : x ≤ K*eps*c := by
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hk he0) hbc hb
      (mul_nonneg (hD0.trans_le hDK).le he0))
  have widenR {x : ℝ} (h : U/C ≤ x) : U/D ≤ x :=
    (div_le_div_of_nonneg_left hU.le (by linarith : 0 < C) hCD).trans h
  have hcoarse : U^(-(1 : ℝ))+W^((n : ℝ)-1)*U^(-a-5/2) ≤
      U^(-(1 : ℝ))+W*U^(-(7/2 : ℝ)) := by
    apply add_le_add_right
    apply mul_le_mul _ _ (by positivity) hW.le
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hW hW1
        (show 1 ≤ (n : ℝ)-1 by linarith)
    · exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hdiff := first_strip_bondi_scalar_difference_of_log_bound hU hU1 hW.le hW1 ha1 heta
    (show 2+eta ≤ (n : ℝ) by linarith) hC he0 he1 hrvE hrv hlog0 hlog
    (hpEq ▸ hp) hPV
  rw [← hpEqE, ← hpEq] at hdiff
  have hdg' : |gE-g| ≤ D*eps*U^(-eta)*U^(-(2 : ℝ)) := by
    rw [mul_assoc (D*eps),← Real.rpow_add hU,show -eta + -(2:ℝ) = -2-eta by ring]
    exact widenE hdg (by positivity)
  have hdr' : |rE-r| ≤ D*eps*U^(-eta)*U := by
    have he : U^(-eta)*U = U^(-eta+1) := by
      rw [Real.rpow_add hU,Real.rpow_one]
    rw [mul_assoc (D*eps),he]
    exact widenE (hdr.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by linarith : -eta+1 ≤ a+2-eta)) (by positivity))) (by positivity)
  have hdb' : |bE-b| ≤ D*eps*U^(-eta) :=
    widenE (hdb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by linarith : -eta ≤ 2-eta)) (by positivity))) (by positivity)
  have hdN' : |NE-(1-eps)*N| ≤ D*eps*U^(-eta)*U^(-(1 : ℝ)) := by
    rw [mul_assoc (D*eps),← Real.rpow_add hU]
    exact widenE (hdN.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by linarith : -eta + -(1:ℝ) ≤ 1-alpha-eta)) (by positivity))) (by positivity)
  have hdp' : |pE-(1-eps)*p| ≤ D*eps*U^(-eta)*
      (U^(-(1 : ℝ))+W^(-eta)*(W^((n : ℝ)-1)*U^(-a-5/2))) := by
    rw [← mul_assoc (W^(-eta)),← Real.rpow_add hW,
      show -eta+((n:ℝ)-1) = (n:ℝ)-1-eta by ring]
    exact hdiff.1
  have lower := first_strip_bondi_lower_differences (L := L) hU hU1 hW.le hW1 heta (by linarith)
    hD he0 he1 (widen hgE (by positivity)) (widen hg (by positivity))
    (widenR hrE0) (widenR hr0) (widen hrE hU.le) (widen hr hU.le)
    (widen (hpE.trans (mul_le_mul_of_nonneg_left hcoarse (by positivity))) (by positivity))
    (widen (hp.trans (mul_le_mul_of_nonneg_left hcoarse (by positivity))) (by positivity))
    (hbE.trans hCD) (hb.trans hCD) (widen hN (by positivity)) hdg' hdr' hdiff.2 hdb' hdN'
  have upper := first_strip_gamma_second_difference_with_width Kw hKw hnR hU hU1 hW hW1
    (by simpa only [a,show 1-1/(2*(n:ℝ))+2 = 3-1/(2*(n:ℝ)) by ring] using hwid)
    heta heta1 (le_refl eta) hD0.le he0 he1 (widen hgE (by positivity)) (widen hg (by positivity))
    (widen hrE hU.le) (widen hr hU.le) (widen hpE (by positivity)) (widen hp (by positivity))
    (widen hq (by positivity)) hdg' hdr' hdp' (widenE hdq (by positivity))
  have hcoef : C ≤ K := hCD.trans hDK
  refine ⟨scale hdg hcoef (by positivity) (le_add_of_nonneg_right (by positivity)),
    scale lower.1 (by change k1 ≤ K; dsimp only [K]; linarith) (by positivity) le_rfl,
    scale upper (by change k2 ≤ K; dsimp only [K]; linarith) (by positivity) le_rfl,
    scale hdb hcoef (by positivity) le_rfl,
    scale lower.2.1 (by change k3 ≤ K; dsimp only [K]; linarith) (by positivity) (le_add_of_nonneg_right (by positivity)),
    scale lower.2.2.1 (by change k4 ≤ K; dsimp only [K]; linarith) (by positivity) le_rfl,
    ?_,?_,scale hdN hcoef (by positivity) le_rfl,
    scale lower.2.2.2 (by change k5 ≤ K; dsimp only [K]; linarith) (by positivity) le_rfl⟩
  · apply scale (k := D) _ hDK (by positivity) le_rfl
    apply hdiff.2.trans
    have hpow : U^(-eta)*U^(-(7/2 : ℝ)) ≤ U^(-(10 : ℝ)) := by
      rw [← Real.rpow_add hU]
      exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
    have hsum : U^(-eta)*(U^(-(1 : ℝ))+W*U^(-(7/2 : ℝ))) ≤
        U^(-1-eta)+W*U^(-(10 : ℝ)) := by
      rw [mul_add, ← Real.rpow_add hU, show -eta + -(1:ℝ) = -1-eta by ring,
        mul_left_comm (U^(-eta)) W]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hpow hW.le) _
    rw [mul_assoc (D*eps)]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  · apply scale hdq hcoef (by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)) hW.le) _

/-- Graph node RIIE1-BD (L.2616–2621), paired-field assembly.
At the same source label V, the perturbed null coordinate is the source
coordinate V^epsilon. The compact double-null solutions supply the
canonical radial identities in their own domains. All six families
follow from the displayed primary rows with a uniform coefficient. The
logarithmic ratio requires only the uniform bound and the weighted error. -/
theorem first_strip_bondi_differences_on_slices_of_log_bound (n : ℕ) (L eta C Kw M : ℝ)
    (hn : 4 ≤ n) (hC : 1 ≤ C) (hKw : 1 ≤ Kw)
    (heta : 0 ≤ eta) (heta1 : eta ≤ 1/100) :
    let a := 1-1/(2*(n : ℝ))
    let alpha := a*(a+1)
    ∃ K > 0, ∀ eps u V : ℝ, 0 ≤ eps → eps ≤ 1 → u < 0 → V < 0 →
      ∀ (D DE : Set (ℝ × ℝ)) (O r phi OE rEfield phiE : ℝ × ℝ → ℝ),
      let vE := firstChartCoordinate (n : ℝ) eps V
      let U := |u|
      let W := |V|
      U ≤ 1 → W ≤ 1 → W ≤ Kw*U^((a+2)/(2*(n : ℝ))) →
      IsDoubleNullSolution 3 L D O r phi → IsDoubleNullSolution 3 L DE OE rEfield phiE →
      IsCompact D → IsCompact DE → D ⊆ closure (interior D) → DE ⊆ closure (interior DE) →
      (∀ t : ℝ, ({w : ℝ | (t,w) ∈ D}).OrdConnected) →
      (∀ t : ℝ, ({w : ℝ | (t,w) ∈ DE}).OrdConnected) →
      (∀ z ∈ D, 0 < partialV D r z) → (∀ z ∈ DE, 0 < partialV DE rEfield z) →
      (∀ z ∈ D, 0 < r z) → (∀ z ∈ DE, 0 < rEfield z) →
      (u,V) ∈ D → (u,vE) ∈ DE →
      let inv := Function.invFunOn (bondiMap r) D
      let invE := Function.invFunOn (bondiMap rEfield) DE
      let J := fixedUSlice (bondiMap r '' D) u
      let JE := fixedUSlice (bondiMap rEfield '' DE) u
      UniqueDiffOn ℝ J → UniqueDiffOn ℝ JE →
      let rad := r (u,V)
      let rE := rEfield (u,vE)
      let f := fun rho => phi (inv (u,rho))
      let fE := fun rho => phiE (invE (u,rho))
      let G := fun rho => bondiGamma D O r (inv (u,rho))
      let GE := fun rho => bondiGamma DE OE rEfield (invE (u,rho))
      let bar := fun rho => bondiGammabar D r (inv (u,rho))
      let barE := fun rho => bondiGammabar DE rEfield (invE (u,rho))
      let Nrad := fun rho => partialU D phi (inv (u,rho))
      let NErad := fun rho => partialU DE phiE (invE (u,rho))
      let g := bondiGamma D O r (u,V)
      let gE := bondiGamma DE OE rEfield (u,vE)
      let b := bondiGammabar D r (u,V)
      let bE := bondiGammabar DE rEfield (u,vE)
      let N := partialU D phi (u,V)
      let NE := partialU DE phiE (u,vE)
      let rv := partialV D r (u,V)
      let rvE := partialV DE rEfield (u,vE)
      let pv := partialV D phi (u,V)
      let pvE := partialV DE phiE (u,vE)
      let p := pv/rv
      let pE := pvE/rvE
      let q := iteratedDerivWithin 2 f J rad
      let qE := iteratedDerivWithin 2 fE JE rE
      |gE| ≤ C*U^(-(2 : ℝ)) → |g| ≤ C*U^(-(2 : ℝ)) →
      U/C ≤ rE → U/C ≤ rad → |rE| ≤ C*U → |rad| ≤ C*U →
      |pE| ≤ C*(U^(-(1 : ℝ))+W^((n : ℝ)-1)*U^(-a-5/2)) →
      |p| ≤ C*(U^(-(1 : ℝ))+W^((n : ℝ)-1)*U^(-a-5/2)) →
      |q| ≤ C*(U^(-(2 : ℝ))+W*U^(-(13/2 : ℝ))) →
      |bE| ≤ C → |b| ≤ C → |N| ≤ C*U^(-(1 : ℝ)) →
      |gE-g| ≤ C*eps*U^(-2-eta) →
      |rE-rad| ≤ C*eps*U^(a+2-eta) →
      |bE-b| ≤ C*eps*U^(2-eta) →
      |NE-(1-eps)*N| ≤ C*eps*U^(1-alpha-eta) →
      |qE-(1-eps)*q| ≤ C*eps*(U^(-2-eta)+W*U^(-(25/4 : ℝ))) →
      U^(a+2)/C ≤ rv →
      |Real.log (rvE/rv)| ≤ M → |Real.log (rvE/rv)| ≤ C*eps*U^(-eta) →
      |pvE-(1-eps)*pv| ≤ C*eps*U^(-eta)*(U^(a+1)+W^((n : ℝ)-1-eta)*U^(-(1/2) : ℝ)) →
      (∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i GE JE rE-iteratedDerivWithin i G J rad| ≤
          K*eps*(U^(-2-(i : ℝ)-eta)+W*U^(-(10 : ℝ)))) ∧
      |barE rE-bar rad| ≤ K*eps*U^(2-eta) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |iteratedDerivWithin j barE JE rE-iteratedDerivWithin j bar J rad| ≤
          K*eps*(U^(-(j : ℝ)-eta)+W*U^(-(10 : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |iteratedDerivWithin j fE JE rE-(1-eps)*iteratedDerivWithin j f J rad| ≤
          K*eps*(U^(-(j : ℝ)-eta)+W*U^(-(10 : ℝ)))) ∧
      |NErad rE-(1-eps)*Nrad rad| ≤ K*eps*U^(1-alpha-eta) ∧
      |derivWithin NErad JE rE-(1-eps)*derivWithin Nrad J rad| ≤
        K*eps*(U^(-2-eta)+W*U^(-(10 : ℝ))) := by
  intro a alpha
  obtain ⟨K,hK,hbounds⟩ := first_strip_bondi_pair_bounds_of_log_bound n L eta C Kw M hn hC hKw heta heta1
  refine ⟨K,hK,?_⟩
  intro eps u V he0 he1 hu hv D DE O r phi OE rEfield phiE vE U W hU1 hW1 hwidth
    hsol hsolE hcompact hcompactE hclosed hclosedE hsections hsectionsE hrv hrvE hr hrE hp hpE
    inv invE J JE hJ hJE rad rE f fE G GE bar barE Nrad NErad g gE b bE N NE rv rvE pv pvE p pE q qE
    hgE hg hrE0 hr0 hrE1 hr1 hpsE hps hq hbE hb hN hgd hrd hbd hNd hqd hrlower hlog0 hlog hpd
  obtain ⟨g0,b0,N0,p1,g1,g2,b1,b2,N1⟩ :=
    compact_bondi_difference_identities hsol hcompact hclosed hsections hrv hr hp hJ
  obtain ⟨g0E,b0E,N0E,p1E,g1E,g2E,b1E,b2E,N1E⟩ :=
    compact_bondi_difference_identities hsolE hcompactE hclosedE hsectionsE hrvE hrE hpE hJE
  obtain ⟨h0,h1,h2,hb0,hb1,hb2,hp1,hp2,hn0,hn1⟩ := hbounds U W eps gE g rE rad pE p qE q
    bE b NE N rvE rv pvE pv (abs_pos.mpr hu.ne) hU1 (abs_pos.mpr hv.ne) hW1 hwidth
    he0 he1 hgE hg hrE0 hr0 hrE1 hr1 hpsE hps hq hbE hb hN hgd hrd hbd hNd hqd (hrvE _ hpE)
    hrlower rfl rfl hlog0 hlog hpd
  change G rad = g at g0
  change GE rE = gE at g0E
  change bar rad = b at b0
  change barE rE = bE at b0E
  change Nrad rad = N at N0
  change NErad rE = NE at N0E
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    interval_cases i
    · simpa only [iteratedDerivWithin_zero,g0,g0E,Nat.cast_zero,sub_zero] using h0
    · rw [g1E,g1]
      convert h1 using 1 <;> norm_num <;> ring
    · rw [g2E,g2]
      convert h2 using 1 <;> norm_num <;> ring
  · rw [b0E,b0]
    exact hb0
  · intro j hj hj2
    interval_cases j
    · rw [b1E,b1]
      exact_mod_cast hb1
    · rw [b2E,b2]
      exact_mod_cast hb2
  · intro j hj hj2
    interval_cases j
    · rw [p1E,p1]
      exact_mod_cast hp1
    · exact_mod_cast hp2
  · rw [N0E,N0]
    exact hn0
  · rw [N1E,N1]
    exact hn1

end CriticalCollapse.RiiEps
