module

public import CriticalCollapse.Proofs.Ria279.C3PhiNumeratorSourceFive
public import CriticalCollapse.Proofs.Ria279.C3PhiScalarTransportFive
public import CriticalCollapse.Proofs.Ria279.F2RegularFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c3-phi-estimates, scalar
third-derivative clause (arXiv v1 L.1263; RI-GAPS-B L306–323), under source
inputs, the RIB-F2 predecessor bound and qualitative C4 scalar regularity.
The frozen-parent wrapper derives the latter from landed smoothness. -/
theorem ribC3phi_scalarThird_smooth_of_inputs5 {Λ c K C Fbound uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    (hunit : |uIn| ≤ 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    (hφ4 : ContDiffOn ℝ 4 φ (regionK (c^2) K uIn))
    (hFbound : 0 ≤ Fbound)
    (hF2 : ∀ p ∈ regionK (c^2) K uIn,
      |partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn)
        (scalarForcing (regionK (c^2) K uIn) r c)) p| ≤
        Fbound*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let J := (|Λ|/2)*(C*(1+L)+3*C/4)
    let CF := (2*C+(|Λ|/2)*C)+(2*C+4*J)+4*C
    let CN := CF+3*T+((|Λ|/2)*C)*T+(4*J)*T
    let CA := 2*CN
    let CL := C*(1+L)
    let Q19 := T*(1+T)+T+T*(1+CA)+CA+(|Λ|/2)*CL
    let Q20 := 1+|Λ|/2+4*Q19
    let CQl := 4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2
    let CSa := C*(1+T)^2+T+T^2/2
    let CSb := C*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
    let C3R := CSa+2*CSb+CQl
    let C3B := 1+|C3R|
    let CB := 3*CN
    let CU := (|Λ|/2)*C
    let N := Fbound+5*CB+4*(4*J)*T+2*CU*CA+J*T+C3B*T
    let NC := 1+|N|
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D, |partialV D (partialV D (partialV D f)) p| ≤
      (8*NC)*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B CB CU N NC D f
  have hNC : 0 ≤ NC := add_nonneg zero_le_one (abs_nonneg N)
  have hNNC : N ≤ NC := by
    change N ≤ 1+|N|
    exact (le_abs_self N).trans (le_add_of_nonneg_left zero_le_one)
  have HN := ribC3phi_numerator_source_of_inputs5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ hFbound hF2
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hreg := c2phiMain_forcingRegularity_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf4 : ContDiffOn ℝ 4 f D := hφ4.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 4 (phi c) D0).mono hD0)
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  have he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => scalarForcing D r c q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D := by
    intro q hq
    have hh := hreg.2 hq
    dsimp only at hh ⊢
    linarith only [hh]
  have hNbound (p : ℝ × ℝ) (hpD : p ∈ D) :
      |partialV D (partialV D (scalarForcing D r c)) p-
        5*partialV D r p*partialU D (partialV D (partialV D f)) p-
        4*partialV D (partialV D r) p*partialU D (partialV D f) p-
        2*partialU D (partialV D r) p*partialV D (partialV D f) p-
        partialU D (partialV D (partialV D r)) p*partialV D f p-
        partialV D (partialV D (partialV D r)) p*partialU D f p| ≤
      NC*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
    have hh := HN p hpD
    change |partialV D (partialV D (scalarForcing D r c)) p-
        5*partialV D r p*partialU D (partialV D (partialV D f)) p-
        4*partialV D (partialV D r) p*partialU D (partialV D f) p-
        2*partialU D (partialV D r) p*partialV D (partialV D f) p-
        partialU D (partialV D (partialV D r)) p*partialV D f p-
        partialV D (partialV D (partialV D r)) p*partialU D f p| ≤
      N*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 at hh
    have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
    have hV : 0 < |p.2| := abs_pos.mpr (hD0 hpD).2.ne
    have hew := ribF2_finalWeight (d := c^2) hU hV
    have hm := mul_le_mul_of_nonneg_right hNNC
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) (c^2+1)) (Real.rpow_nonneg (abs_nonneg p.2) (-c^2-2)))
    calc
      _ ≤ N*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 := hh
      _ = N*(|p.1|^(c^2+1)*|p.2|^(-c^2-2)) := by
        rw [show N*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 = N*((|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2) by ring,hew]
      _ ≤ NC*(|p.1|^(c^2+1)*|p.2|^(-c^2-2)) := hm
      _ = _ := by rw [mul_assoc]
  have Hoff := ribC3phi_scalarThird_of_transportNumerator hs.2.1 hD0 hs.2.2.2.1 hf4
    (hreg.1.differentiableOn (by norm_num))
    (fun p hpD hlt => ribF2_forcing_regular hs hD0 hpD ((garfExact_radius_sign (hD0 hpD)).2.1.mpr hlt).ne')
    hcl (fun p hpD => riaEs_region_triangle (sq_nonneg c) hK hpD)
    (fun p hpD => ⟨(E p hpD).1.2.2.2.2.1,(E p hpD).1.2.2.2.2.2.1⟩) hNC he hNbound
  have ha := contDiffOn_partialV (n := 1)
    (contDiffOn_partialV (n := 2) (contDiffOn_partialV (n := 3) hf4 hs.2.1) hs.2.1) hs.2.1
  intro p hpD
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
      (show p.1 ∈ Ico uIn 0 from ⟨hpD.1,hpD.2.1⟩)
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 (p.1+h)) : (p.1,t) ∈ D := by
      have hh0 : t-p.1 ∈ Icc (0:ℝ) h := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
      simpa using htube p.1 ⟨le_rfl,htb.le⟩ (t-p.1) hh0
    have hc0 : ContinuousOn (fun t => |partialV D (partialV D (partialV D f)) (p.1,t)|) (Icc p.1 (p.1+h)) :=
      ha.continuousOn.abs.comp (by fun_prop) hseg
    have hw : ContinuousOn (fun t => (8*NC)*|p.1|^(c^2+1)*|t|^(-c^2-2)) (Icc p.1 (p.1+h)) :=
      (continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_pos.mpr (hD0 (hseg t ht)).2.ne).ne')).const_mul _
    have hclosure : closure (Ioc p.1 (p.1+h)) = Icc p.1 (p.1+h) := closure_Ioc (by linarith only [hh])
    have hbnd (t : ℝ) (ht : t ∈ Ioc p.1 (p.1+h)) :
        |partialV D (partialV D (partialV D f)) (p.1,t)| ≤ (8*NC)*|p.1|^(c^2+1)*|t|^(-c^2-2) :=
      Hoff _ (hseg t ⟨ht.1.le,ht.2⟩) ht.1
    have hx : p.1 ∈ closure (Ioc p.1 (p.1+h)) := by rw [hclosure]; exact ⟨le_rfl,by linarith only [hh]⟩
    have hb := le_on_closure hbnd (by simpa only [hclosure] using hc0)
      (by simpa only [hclosure] using hw) hx
    rw [eq]
    exact hb
  · exact Hoff p hpD (lt_of_le_of_ne hpD.2.2.1 hdg)

end CriticalCollapse.Ria279
