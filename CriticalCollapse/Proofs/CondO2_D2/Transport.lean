module

public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.O2Chain.D2SegmentDuhamel
public import CriticalCollapse.Proofs.O2Chain.D2KernelComparison

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set MeasureTheory O2Chain

set_option autoImplicit false

/-- A relatively open patch keeps the radius and its outgoing derivative positive
along the characteristic, even if the ambient solution includes its centre. -/
theorem positivePatch {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hSD : S ⊆ D)
    (hS : ∀ p ∈ S, 0 < r p ∧ 0 < partialV D r p) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ S ⊆ D ∩ O ∧
      ∀ p ∈ D ∩ O, 0 < r p ∧ 0 < partialV D r p := by
  have hR := hSol.2.2.2.1.continuousOn
  have hV := (DoubleNull.contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  obtain ⟨Orad, hOrad, hr⟩ := continuousOn_iff'.mp hR (Ioi 0) isOpen_Ioi
  obtain ⟨Oout, hOout, hv⟩ := continuousOn_iff'.mp hV (Ioi 0) isOpen_Ioi
  refine ⟨Orad ∩ Oout, hOrad.inter hOout, ?_, ?_⟩
  · intro p hp
    have hpD := hSD hp
    have pr : p ∈ r ⁻¹' Ioi 0 ∩ D := ⟨(hS p hp).1, hpD⟩
    have pv : p ∈ (partialV D r) ⁻¹' Ioi 0 ∩ D := ⟨(hS p hp).2, hpD⟩
    rw [hr] at pr
    rw [hv] at pv
    exact ⟨hpD, pr.1, pv.1⟩
  · intro p hp
    have pr : p ∈ Orad ∩ D := ⟨hp.2.1, hp.1⟩
    have pv : p ∈ Oout ∩ D := ⟨hp.2.2, hp.1⟩
    rw [← hr] at pr
    rw [← hv] at pv
    exact ⟨pr.1, pv.1⟩

/-- The pointwise transport and regularity within the original solution domain. -/
theorem secondTransportAt {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ}
    (hp : p ∈ D ∩ closure (interior D)) (hr : 0 < r p) (hv : 0 < partialV D r p) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    DifferentiableWithinAt ℝ Θ D p ∧
      partialU D Θ p = -bondiSecondCoefficient Λ D Ω r p * Θ p +
        bondiSecondSource Λ D Ω r φ p := by
  intro Θ
  obtain ⟨O, hO, hsub, hpos⟩ := positivePatch hSol
    (singleton_subset_iff.mpr hp.1) (S := {p}) (by
      intro q hq
      obtain rfl : q = p := mem_singleton_iff.mp hq
      exact ⟨hr, hv⟩)
  have hPO := hsub (mem_singleton p)
  have hr' q hq := (hpos q hq).1.ne'
  have hv' q hq := (hpos q hq).2.ne'
  refine ⟨?_, o2D2_secondTransport_local hSol hO hPO hp.2 hr' hv'⟩
  have h := (o2D2_transportRegularity_local hSol hO hr' hv').1.differentiableOn one_ne_zero p hPO
  exact h.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin D (hO.mem_nhds hPO.2))

/-- A background derivative within its original domain transfers to the
perturbed domain when that domain is locally contained in the background. -/
theorem differenceTransport_of_nearby
    {Λ ε : ℝ} {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    {p : ℝ × ℝ}
    (hp : p ∈ D ∩ closure (interior D))
    (hpe : p ∈ De ∩ closure (interior De))
    (hnear : D ∈ nhdsWithin p De)
    (hr : 0 < r p) (hv : 0 < partialV D r p)
    (hre : 0 < re p) (hve : 0 < partialV De re p) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun z => Θe z - (1 - ε) * Θ z
    let Pe := bondiSecondCoefficient Λ De Ωe re
    let P := bondiSecondCoefficient Λ D Ω r
    let F := fun z => bondiSecondSource Λ De Ωe re φe z -
      (1 - ε) * bondiSecondSource Λ D Ω r φ z
    partialU De Ψ p =
      -Pe p * Ψ p + F p - (1 - ε) * (Pe p - P p) * Θ p := by
  intro Θ Θe Ψ Pe P F
  obtain ⟨hd, hΘ⟩ := secondTransportAt hSol hp hr hv
  obtain ⟨hde, hΘe⟩ := secondTransportAt hSole hpe hre hve
  have hDer : HasFDerivWithinAt Θ (fderivWithin ℝ Θ D p) De p :=
    hd.hasFDerivWithinAt.mono_of_mem_nhdsWithin hnear
  have hU : partialU De Θ p = partialU D Θ p :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
      (hDer.fderivWithin (hSole.2.1 p hpe.1))
  have hsd : DifferentiableWithinAt ℝ Θ De p := hDer.differentiableWithinAt
  change partialU De (fun z => Θe z - (1 - ε) * Θ z) p = _
  rw [DoubleNull.partialU_sub (hSole.2.1 p hpe.1) hde (hsd.const_mul (1 - ε)),
    GT03.partialU_const_mul _ (hSole.2.1 p hpe.1) hsd, hU, hΘ, hΘe]
  dsimp only [Pe, P, F, Ψ, Θ, Θe]
  ring

/-- On a common domain with unique derivatives, the original-domain
transport derivatives subtract directly. The same formula holds within
the perturbed domain precisely when the difference is differentiable
there or the physical transport expression is zero. -/
theorem differenceTransport_commonDomain
    {Λ ε : ℝ} {D De W : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    {p : ℝ × ℝ} (hp : p ∈ D ∩ closure (interior D))
    (hpe : p ∈ De ∩ closure (interior De))
    (hW : UniqueDiffOn ℝ W) (hpW : p ∈ W) (hWB : W ⊆ D) (hWE : W ⊆ De)
    (hr : 0 < r p) (hv : 0 < partialV D r p)
    (hre : 0 < re p) (hve : 0 < partialV De re p) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun z => Θe z - (1 - ε) * Θ z
    let Pe := bondiSecondCoefficient Λ De Ωe re
    let Pb := bondiSecondCoefficient Λ D Ω r
    let F := fun z => bondiSecondSource Λ De Ωe re φe z -
      (1 - ε) * bondiSecondSource Λ D Ω r φ z
    let rhs := -Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θ p
    partialU W Ψ p = rhs ∧
      (partialU De Ψ p = rhs ↔ DifferentiableWithinAt ℝ Ψ De p ∨ rhs = 0) := by
  intro Θ Θe Ψ Pe Pb F rhs
  obtain ⟨hΘ, hB⟩ := secondTransportAt hSol hp hr hv
  obtain ⟨hΘe, hE⟩ := secondTransportAt hSole hpe hre hve
  have hBW : DifferentiableWithinAt ℝ Θ W p := hΘ.mono hWB
  have hEW : DifferentiableWithinAt ℝ Θe W p := hΘe.mono hWE
  have hCommon : partialU W Ψ p = rhs := by
    change partialU W (fun z => Θe z - (1 - ε) * Θ z) p = _
    rw [DoubleNull.partialU_sub (hW p hpW) hEW (hBW.const_mul (1 - ε)),
      GT03.partialU_const_mul _ (hW p hpW) hBW,
      Model2.partialU_subset hWB hW hpW hΘ, Model2.partialU_subset hWE hW hpW hΘe,
      hB, hE]
    dsimp only [rhs, Pe, Pb, F, Ψ]
    ring
  classical
  refine ⟨hCommon, ?_⟩
  by_cases hd : DifferentiableWithinAt ℝ Ψ De p
  · have h := (Model2.partialU_subset hWE hW hpW hd).symm.trans hCommon
    simp [hd, h]
  · simp [hd, partialU, fderivWithin_zero_of_not_differentiableWithinAt hd, eq_comm]

set_option backward.isDefEq.respectTransparency false in
/-- The transport identity on the closed outgoing characteristic uses the
physical derivative in each solution domain. It holds at both endpoints. -/
theorem differenceTransport_within_ray
    {Λ ε a b v : ℝ} {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    (hseg : ∀ t ∈ Icc a b, (t,v) ∈ D ∩ closure (interior D) ∧
      0 < r (t,v) ∧ 0 < partialV D r (t,v))
    (hsege : ∀ t ∈ Icc a b, (t,v) ∈ De ∩ closure (interior De) ∧
      0 < re (t,v) ∧ 0 < partialV De re (t,v))
    {t : ℝ} (ht : t ∈ Icc a b) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun z => Θe z - (1 - ε) * Θ z
    let Pe := bondiSecondCoefficient Λ De Ωe re
    let Pb := bondiSecondCoefficient Λ D Ω r
    let F := fun z => bondiSecondSource Λ De Ωe re φe z -
      (1 - ε) * bondiSecondSource Λ D Ω r φ z
    HasDerivWithinAt (fun s => Ψ (s,v))
      (-Pe (t,v) * Ψ (t,v) + F (t,v) - (1 - ε) * (Pe (t,v) - Pb (t,v)) * Θ (t,v))
      (Icc a b) t := by
  intro Θ Θe Ψ Pe Pb F
  obtain ⟨hp, hr, hv⟩ := hseg t ht
  obtain ⟨hpe, hre, hve⟩ := hsege t ht
  obtain ⟨hΘ, hEq⟩ := secondTransportAt hSol hp hr hv
  obtain ⟨hΘe, hEqe⟩ := secondTransportAt hSole hpe hre hve
  change DifferentiableWithinAt ℝ Θ D (t,v) at hΘ
  change DifferentiableWithinAt ℝ Θe De (t,v) at hΘe
  have hline : HasDerivWithinAt (fun s : ℝ => (s,v)) ((1 : ℝ),(0 : ℝ)) (Icc a b) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
  have hf : HasFDerivWithinAt Θ (fderivWithin ℝ Θ D (t,v)) D (t,v) :=
    hΘ.hasFDerivWithinAt
  have hfe : HasFDerivWithinAt Θe (fderivWithin ℝ Θe De (t,v)) De (t,v) :=
    hΘe.hasFDerivWithinAt
  have hd := hf.comp_hasDerivWithinAt t hline (fun s hs => (hseg s hs).1.1)
  have hde := hfe.comp_hasDerivWithinAt t hline (fun s hs => (hsege s hs).1.1)
  change HasDerivWithinAt (fun s => Θ (s,v)) (partialU D Θ (t,v)) (Icc a b) t at hd
  change HasDerivWithinAt (fun s => Θe (s,v)) (partialU De Θe (t,v)) (Icc a b) t at hde
  have h := hde.sub (hd.const_mul (1 - ε))
  rw [hEq, hEqe] at h
  convert h using 1
  dsimp only [Pe, Pb, F, Ψ, Θ, Θe]
  ring

/-- Outside the closure of its derivative domain, the background Bondi
expression vanishes by the definition of the within-set derivative. -/
theorem secondRadial_zero_outside {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∉ closure D) :
    bondiRadial D r (bondiRadial D r φ) p = 0 := by
  simp [bondiRadial, partialV, fderivWithin_zero_of_notMem_closure hp]

/-- If exterior points of the background domain accumulate from within the
perturbed domain, a nonzero background second radial trace prevents the
literal difference from being differentiable within the perturbed domain. -/
theorem differenceDerivative_zero_at_exterior_edge
    {ε : ℝ} {D De : Set (ℝ × ℝ)} {r φ re φe : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (he : 1 - ε ≠ 0)
    (hedge : p ∈ closure (De \ closure D)) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    DifferentiableWithinAt ℝ Θe De p → Θ p ≠ 0 →
      partialU De (fun z => Θe z - (1 - ε) * Θ z) p = 0 := by
  intro Θ Θe hde hnz
  have : Filter.NeBot (nhdsWithin p (De \ closure D)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hedge
  have hzero : Filter.Tendsto Θ (nhdsWithin p (De \ closure D)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := p) (s := De \ closure D)] with z hz
    exact (secondRadial_zero_outside (r := r) (φ := φ) hz.2).symm
  have hnc : ¬ ContinuousWithinAt Θ De p := by
    intro hc
    exact hnz (tendsto_nhds_unique (hc.mono sdiff_subset) hzero)
  have hnd : ¬ DifferentiableWithinAt ℝ (fun z => Θe z - (1 - ε) * Θ z) De p := by
    intro hd
    apply hnc
    have h := (hde.continuousWithinAt.sub hd.continuousWithinAt).div_const (1 - ε)
    convert h using 1
    funext z
    change Θ z = (Θe z - (Θe z - (1 - ε) * Θ z)) / (1 - ε)
    field_simp [he] <;> ring
  simp [partialU, fderivWithin_zero_of_not_differentiableWithinAt hnd]

/-- The intended ambient identity fails when an exterior trace forces
the derivative of the literal difference to zero but the two physical
transport derivatives have nonzero difference. -/
theorem differenceTransport_ne_at_exterior_edge
    {Λ ε : ℝ} {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    (hp : p ∈ D ∩ closure (interior D)) (hpe : p ∈ De ∩ closure (interior De))
    (hr : 0 < r p) (hv : 0 < partialV D r p)
    (hre : 0 < re p) (hve : 0 < partialV De re p)
    (he : 1 - ε ≠ 0) (hedge : p ∈ closure (De \ closure D)) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun z => Θe z - (1 - ε) * Θ z
    let Pe := bondiSecondCoefficient Λ De Ωe re
    let Pb := bondiSecondCoefficient Λ D Ω r
    let F := fun z => bondiSecondSource Λ De Ωe re φe z -
      (1 - ε) * bondiSecondSource Λ D Ω r φ z
    Θ p ≠ 0 →
    partialU De Θe p - (1 - ε) * partialU D Θ p ≠ 0 →
    partialU De Ψ p ≠ -Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θ p := by
  intro Θ Θe Ψ Pe Pb F hΘ hnonzero
  obtain ⟨_, hB⟩ := secondTransportAt hSol hp hr hv
  obtain ⟨hde, hE⟩ := secondTransportAt hSole hpe hre hve
  have hzero : partialU De Ψ p = 0 :=
    differenceDerivative_zero_at_exterior_edge he hedge hde hΘ
  have hRhs : -Pe p * Ψ p + F p - (1 - ε) * (Pe p - Pb p) * Θ p =
      partialU De Θe p - (1 - ε) * partialU D Θ p := by
    rw [hB, hE]
    dsimp only [Pe, Pb, F, Ψ]
    ring
  rw [hzero, hRhs]
  exact Ne.symm hnonzero

/-- Subtract the two exact transport identities on a fixed outgoing ray.
The ambient domains of the two solutions may differ. -/
theorem characteristicTransport
    {Λ a b v ε : ℝ} {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    (hΛ : Λ < 0) (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∩ closure (interior D) ∧
      0 < r (t, v) ∧ 0 < partialV D r (t, v) ∧ 0 < Model2.renormLapse D Ω r (t, v))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∩ closure (interior De) ∧
      0 < re (t, v) ∧ 0 < partialV De re (t, v) ∧ partialU De re (t, v) ≤ 0) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun z => Θe z - (1 - ε) * Θ z
    let K := fun t => Real.sqrt (re (t, v) / re (a, v)) *
      (partialV De re (t, v) / partialV De re (a, v)) ^ 2
    let Pe := bondiSecondCoefficient Λ De Ωe re
    let P := bondiSecondCoefficient Λ D Ω r
    let F := fun z => bondiSecondSource Λ De Ωe re φe z -
      (1 - ε) * bondiSecondSource Λ D Ω r φ z
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let A := fun z => (1 - ε) * Λ * γ z * r z * (γe z / γ z - 1) * Θ z
    let M := fun z => partialU De re z / (2 * re z) - partialU D r z / (2 * r z)
    let G := fun z => (1 - ε) * (M z + Λ * γe z * (re z - r z)) * Θ z
    (partialU De Θe (a, v) - (1 - ε) * partialU D Θ (a, v) =
      -Pe (a, v) * Ψ (a, v) + F (a, v) - (1 - ε) * (Pe (a, v) - P (a, v)) * Θ (a, v)) ∧
    (∀ t ∈ Icc a b, K t = Real.exp (∫ s in a..t, Pe (s, v)) ∧ K t ∈ Icc 0 1) ∧
    Ψ (a, v) = K b * Ψ (b, v) - (∫ t in a..b, K t * (F (t, v) - A (t, v) - G (t, v))) := by
  intro Θ Θe Ψ K Pe P F γ γe A M G
  have hstart : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨hpa, hr, hv, _⟩ := hseg a hstart
  obtain ⟨hpae, hre, hve, _⟩ := hsege a hstart
  refine ⟨?_, ?_, ?_⟩
  · rw [(secondTransportAt hSol hpa hr hv).2, (secondTransportAt hSole hpae hre hve).2]
    dsimp only [Pe, P, F, Ψ, Θ, Θe]
    ring
  · intro t ht
    have hloc (s : ℝ) (hs : s ∈ Icc a t) := hsege s ⟨hs.1, hs.2.trans ht.2⟩
    have hS2 : IsDoubleNullSolution 2 Λ De Ωe re φe :=
      Trans.isDoubleNullSolution_of_le hSole (by decide) (by decide)
    obtain ⟨hK, hKrange⟩ := o2D2_solutionPropagator hS2 hΛ ht.1
      (fun s hs => (hloc s hs).1.1) (fun s hs => (hloc s hs).2.1)
      (fun s hs => (hloc s hs).2.2.1) (fun s hs => (hloc s hs).2.2.2)
    exact ⟨hK.symm, hKrange⟩
  · have hTransport := o2D2_solutionDuhamel_of_segment hSol hSole hab
      (fun t ht => ⟨(hseg t ht).1, (hseg t ht).2.1, (hseg t ht).2.2.1⟩)
      (fun t ht => ⟨(hsege t ht).1, (hsege t ht).2.1, (hsege t ht).2.2.1⟩) ε
    calc
      Ψ (a, v) = K b * Ψ (b, v) -
          (∫ t in a..b, K t *
            (F (t, v) - (1 - ε) * (Pe (t, v) - P (t, v)) * Θ (t, v))) := hTransport
      _ = _ := ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hC := o2D2_coefficientSplit (De := De) (Ω2e := Ωe) (re := re) (Λ := Λ)
      (hseg t ht).2.2.2.ne'
    dsimp only at hC
    change K t * (F (t, v) - (1 - ε) * (Pe (t, v) - P (t, v)) * Θ (t, v)) = _
    rw [show Pe (t, v) - P (t, v) =
      M (t, v) + Λ * γ (t, v) * r (t, v) * (γe (t, v) / γ (t, v) - 1) +
        Λ * γe (t, v) * (re (t, v) - r (t, v)) from hC]
    dsimp only [A, G]
    ring

end CriticalCollapse.Cond.O2D2
