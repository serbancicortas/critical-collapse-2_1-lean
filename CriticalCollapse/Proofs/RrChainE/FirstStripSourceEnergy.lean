module

public import CriticalCollapse.Proofs.RrChainE.FirstStripTransport

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4).
Restricting the two frozen wave equations to incoming and outgoing
segments supplies the derivatives and transports used by the energy
identities. The slices may include the boundary of the solution domain. -/
theorem rr64c1_sourceEnergySlices {D : Set (ℝ × ℝ)} {Λ eps : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {mu : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D O r phi)
    (hsolE : IsDoubleNullSolution 3 Λ D OE rE phiE)
    {T : Set (ℝ × ℝ)} (hTD : T ⊆ D) (hInt : T ⊆ closure (interior D))
    (hr : ∀ p ∈ T, r p ≠ 0) (hrE : ∀ p ∈ T, rE p ≠ 0)
    (hmu₀ : ∀ p ∈ T, mu p.2 ≠ 0)
    (hmu : ∀ p ∈ T, DifferentiableWithinAt ℝ mu (Prod.snd '' D) p.2) :
    let P := fun p => mu p.2*partialV D phiE p-(1-eps)*partialV D phi p
    let Q := fun p => partialU D phiE p-(1-eps)*partialU D phi p
    let au := fun p => partialU D rE p/rE p
    let bv := fun p => mu p.2*(partialV D rE p/rE p)
    let bu := fun p => partialV D rE p/rE p
    let G := fun p => -(1-eps)*
      ((au p-partialU D r p/r p)*partialV D phi p+(bv p-partialV D r p/r p)*partialU D phi p)
    let H := fun p => -au p*(mu p.2)⁻¹*P p-(1-eps)*
      ((au p*(mu p.2)⁻¹-partialU D r p/r p)*partialV D phi p+
        (bu p-partialV D r p/r p)*partialU D phi p)
    ContinuousOn P T ∧ ContinuousOn Q T ∧ ContinuousOn au T ∧
      ContinuousOn bv T ∧ ContinuousOn bu T ∧ ContinuousOn G T ∧ ContinuousOn H T ∧
    (∀ {S : Set ℝ} {x y : ℝ}, MapsTo (fun z => (z,y)) S T → x ∈ S →
      HasDerivWithinAt (fun z => P (z,y)) (partialU D P (x,y)) S x ∧
      2*partialU D P (x,y)+au (x,y)*P (x,y) = -bv (x,y)*Q (x,y)+G (x,y)) ∧
    (∀ {S : Set ℝ} {x y : ℝ}, MapsTo (fun z => (x,z)) S T → y ∈ S →
      HasDerivWithinAt (fun z => Q (x,z)) (partialV D Q (x,y)) S y ∧
      2*partialV D Q (x,y)+bu (x,y)*Q (x,y) = H (x,y)) := by
  intro P Q au bv bu G H
  have hD := hsol.2.1
  have hphi : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hphiE : ContDiffOn ℝ 2 phiE D := hsolE.2.2.2.2.1.of_le (by norm_num)
  have hrad : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hradE : ContDiffOn ℝ 2 rE D := hsolE.2.2.2.1.of_le (by norm_num)
  have hproj : MapsTo Prod.snd T (Prod.snd '' D) :=
    fun p hp => mem_image_of_mem Prod.snd (hTD hp)
  have hmuC : ContinuousOn (fun p : ℝ × ℝ => mu p.2) T :=
    fun p hp => (hmu p hp).continuousWithinAt.comp
      continuous_snd.continuousWithinAt hproj
  have hInv := hmuC.inv₀ hmu₀
  have hRadius := hrad.continuousOn.mono hTD
  have hRadiusE := hradE.continuousOn.mono hTD
  have hV := (contDiffOn_partialV (n := 1) hphi hD).continuousOn.mono hTD
  have hU := (contDiffOn_partialU (n := 1) hphi hD).continuousOn.mono hTD
  have hVE := (contDiffOn_partialV (n := 1) hphiE hD).continuousOn.mono hTD
  have hUE := (contDiffOn_partialU (n := 1) hphiE hD).continuousOn.mono hTD
  have hP : ContinuousOn P T := (hmuC.mul hVE).sub (hV.const_mul (1-eps))
  have hQ : ContinuousOn Q T := hUE.sub (hU.const_mul (1-eps))
  have hau : ContinuousOn au T :=
    ((contDiffOn_partialU (n := 1) hradE hD).continuousOn.mono hTD).div hRadiusE hrE
  have hbu : ContinuousOn bu T :=
    ((contDiffOn_partialV (n := 1) hradE hD).continuousOn.mono hTD).div hRadiusE hrE
  have hbv : ContinuousOn bv T := hmuC.mul hbu
  have ha : ContinuousOn (fun p => partialU D r p/r p) T :=
    ((contDiffOn_partialU (n := 1) hrad hD).continuousOn.mono hTD).div hRadius hr
  have hb : ContinuousOn (fun p => partialV D r p/r p) T :=
    ((contDiffOn_partialV (n := 1) hrad hD).continuousOn.mono hTD).div hRadius hr
  have hG : ContinuousOn G T :=
    (((hau.sub ha).mul hV).add ((hbv.sub hb).mul hU)).const_mul (-(1-eps))
  have hH : ContinuousOn H T :=
    ((hau.neg.mul hInv).mul hP).sub
      (((((hau.mul hInv).sub ha).mul hV).add ((hbu.sub hb).mul hU)).const_mul (1-eps))
  have hTransport (p : ℝ × ℝ) (hp : p ∈ T) :=
    rr64c1_sourceTransports (eps := eps) hsol hsolE (hTD hp) (hInt hp)
      (hr p hp) (hrE p hp) (hmu₀ p hp) (hmu p hp)
  refine ⟨hP,hQ,hau,hbv,hbu,hG,hH,?_,?_⟩
  · intro S x y hLine hx
    have hp := hLine hx
    have hd := hTD hp
    have hFactor := (rr64c1_chartFactor (hD _ hd) (hmu _ hp)).1
    have hdP : DifferentiableWithinAt ℝ P D (x,y) :=
      (hFactor.fun_mul (differentiableWithinAt_partialV hphiE hD hd)).sub
        ((differentiableWithinAt_partialV hphi hD hd).const_mul (1-eps))
    have hdLine : HasDerivWithinAt (fun z : ℝ => (z,y)) (1,0) S x :=
      (hasDerivWithinAt_id x S).prodMk (hasDerivWithinAt_const x S y)
    refine ⟨?_, ?_⟩
    · simpa only [partialU, Function.comp_def] using
        hdP.hasFDerivWithinAt.comp_hasDerivWithinAt x hdLine (fun _ hz => hTD (hLine hz))
    · simpa only [P,Q,au,bv,G,sub_eq_add_neg,neg_mul] using (hTransport (x,y) hp).1
  · intro S x y hLine hy
    have hp := hLine hy
    have hd := hTD hp
    have hdQ : DifferentiableWithinAt ℝ Q D (x,y) :=
      (differentiableWithinAt_partialU hphiE hD hd).sub
        ((differentiableWithinAt_partialU hphi hD hd).const_mul (1-eps))
    have hdLine : HasDerivWithinAt (fun z : ℝ => (x,z)) (0,1) S y :=
      (hasDerivWithinAt_const y S x).prodMk (hasDerivWithinAt_id y S)
    refine ⟨?_, ?_⟩
    · simpa only [partialV, Function.comp_def] using
        hdQ.hasFDerivWithinAt.comp_hasDerivWithinAt y hdLine (fun _ hz => hTD (hLine hz))
    · exact (hTransport (x,y) hp).2

end CriticalCollapse.RrChainE
