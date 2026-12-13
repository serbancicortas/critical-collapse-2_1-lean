module

public import CriticalCollapse.Proofs.RiEps.TransportJet
public import CriticalCollapse.Proofs.RiEps.ScalarThirdSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.4, U4): the actual scalar
mixed third derivative obeys the k=3 centre transport bound. The source
derivative, commutations and differentiability of the transported jet
are proved using only C3 fields. The numerical six-product majorant is
an auxiliary input to be instantiated from the complete predecessors. -/
theorem scalarWave_secondU_firstV_transport
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
      partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0)
    {u v M : ℝ} (huv : u < v)
    (hsegment : ∀ t ∈ Icc u v, (u,t) ∈ D) (hr0 : r (u,u) = 0)
    (hp : ∀ t ∈ Icc u v, 1/4 ≤ partialV D r (u,t))
    (hsource : ∀ t ∈ Icc u v,
      |-4*partialU D (partialV D r) (u,t)*partialU D (partialV D phi) (u,t)-
        3*partialU D r (u,t)*partialU D (partialV D (partialV D phi)) (u,t)-
        partialU D (partialU D (partialV D r)) (u,t)*partialV D phi (u,t)-
        partialU D (partialU D r) (u,t)*partialV D (partialV D phi) (u,t)-
        partialU D (partialV D (partialV D r)) (u,t)*partialU D phi (u,t)-
        partialV D (partialV D r) (u,t)*partialU D (partialU D phi) (u,t)| ≤ M) :
    |partialU D (partialU D (partialV D phi)) (u,v)| ≤ (4/3 : ℝ)*M := by
  let Y := partialU D (partialU D phi)
  let Z := partialV D Y
  let H := fun q => -3*partialU D r q*partialU D (partialV D phi) q-
    partialU D (partialU D r) q*partialV D phi q-
    partialU D (partialV D r) q*partialU D phi q
  have hrU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hr hD
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr hD
  have hfU : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hf hD
  have hfV : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have hY : ContDiffOn ℝ 1 Y D := contDiffOn_partialU hfU hD
  have hZ : ContinuousOn Z D := (contDiffOn_partialV (n := 0) hY hD).continuousOn
  have hruu : ContDiffOn ℝ 1 (partialU D (partialU D r)) D := contDiffOn_partialU hrU hD
  have hruv : ContDiffOn ℝ 1 (partialU D (partialV D r)) D := contDiffOn_partialU hrV hD
  have hfuv : ContDiffOn ℝ 1 (partialU D (partialV D phi)) D := contDiffOn_partialU hfV hD
  have hH : ContDiffOn ℝ 1 H D :=
    ((((contDiffOn_const.mul (hrU.of_le (by norm_num))).mul hfuv).sub
      (hruu.mul (hfV.of_le (by norm_num)))).sub
      (hruv.mul (hfU.of_le (by norm_num))))
  have hcont (f : ℝ × ℝ → ℝ) (hh : ContinuousOn f D) :
      ContinuousOn (fun t => f (u,t)) (Icc u v) :=
    hh.comp (continuous_const.prodMk continuous_id).continuousOn hsegment
  have hderiv (f : ℝ × ℝ → ℝ) (hh : DifferentiableOn ℝ f D)
      (t : ℝ) (ht : t ∈ Ioo u v) :
      HasDerivAt (fun s => f (u,s)) (partialV D f (u,t)) t := by
    have hd := (hh (u,t) (hsegment t ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
    exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hbound := centreTransport_firstJet_bound (seam := u) huv ⟨le_rfl,huv.le⟩
    (hcont r hr.continuousOn) hr0
    (hderiv r (hr.differentiableOn (by norm_num)))
    (fun t ht => hp t ⟨ht.1.le,ht.2.le⟩)
    (hderiv Y (hY.differentiableOn (by norm_num)))
    (fun t ht _ => hderiv (partialV D r) (hrV.differentiableOn (by norm_num)) t ht)
    (fun t ht _ => hderiv H (hH.differentiableOn (by norm_num)) t ht)
    (fun t ht => scalarWave_commutedU hD hclosure (hr.of_le (by norm_num)) hf heq
      (hsegment t ⟨ht.1.le,ht.2.le⟩))
    (hcont Z hZ)
    (by
      intro t ht
      change |partialV D H (u,t)-partialV D (partialV D r) (u,t)*Y (u,t)| ≤ M
      rw [scalarWave_secondU_source_partialV hD hclosure hr hf (hsegment t ht)]
      exact hsource t ht)
  have hv := hsegment v ⟨huv.le,le_rfl⟩
  have hswap : EqOn (partialU D (partialV D phi)) (partialV D (partialU D phi)) D :=
    fun q hq => partialU_partialV_comm (hf.of_le (by norm_num)) hD hq (hclosure hq)
  rw [partialU_congr hswap hv,partialU_partialV_comm hfU hD hv (hclosure hv)]
  exact hbound

end CriticalCollapse.RiEps
