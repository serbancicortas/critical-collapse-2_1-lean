module

public import CriticalCollapse.Proofs.BnChainC.Transport
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set DoubleNull

/-- Graph node BNC-08#steps-1-3, vertical slicing
: differentiability within the actual
backward domain gives the one-sided derivative along each closed
characteristic segment, without replacing the domain by an open set. -/
theorem bnc08_vertical_derivative {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u v : ℝ}
    (hd : DifferentiableWithinAt ℝ f D (u,v))
    (hm : MapsTo (fun x : ℝ => (u,x)) I D) :
    HasDerivWithinAt (fun x => f (u,x)) (partialV D f (u,v)) I v := by
  have hline : HasDerivWithinAt (fun x : ℝ => ((u,x) : ℝ × ℝ)) (0,1) I v :=
    ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt
  exact hd.hasFDerivWithinAt.comp_hasDerivWithinAt v hline hm

/-- Graph node BNC-08#steps-1-3, source bound
: Ray u bounds r_uu from first
derivatives alone, so the inhomogeneous scalar source has a bound
independent of the unknown phi_uu. -/
theorem bnc08_second_scalar_source {Λ C ρ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hC : 0 ≤ C) (hρ : 0 < ρ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrpos : ρ ≤ r p)
    (hr : |r p| ≤ C) (hru : |partialU D r p| ≤ C)
    (hrv : |partialV D r p| ≤ C)
    (hpu : |partialU D φ p| ≤ C) (hpv : |partialV D φ p| ≤ C)
    (hwu : |partialU D (fun q => Real.log (Ω q)) p| ≤ C)
    (hpuv : |partialU D (partialV D φ) p| ≤ C)
    (hruv : |partialU D (partialV D r) p| ≤ C) :
    |-(partialV D r p/(2*r p))| ≤ C/(2*ρ) ∧
      |-(partialU D (partialU D r) p*partialV D φ p+
          3*partialU D r p*partialU D (partialV D φ) p+
          partialU D (partialV D r) p*partialU D φ p)/(2*r p)| ≤
        (C^3+C^4+4*C^2)/(2*ρ) := by
  have hr0 : 0 < r p := hρ.trans_le hrpos
  have hruu : |partialU D (partialU D r) p| ≤ C^2+C^3 := by
    rw [(GtMisc.gt22_pureRadius_equations hs hp).1]
    calc
      _ ≤ |partialU D (fun q => Real.log (Ω q)) p| *|partialU D r p|+
          |r p| *|partialU D φ p|^2 := by
            grw [abs_sub]
            rw [abs_mul,abs_mul,abs_pow]
      _ ≤ C*C+C*C^2 := by gcongr
      _ = C^2+C^3 := by ring
  have hnum : |partialU D (partialU D r) p*partialV D φ p+
      3*partialU D r p*partialU D (partialV D φ) p+
      partialU D (partialV D r) p*partialU D φ p| ≤ C^3+C^4+4*C^2 := by
    calc
      _ ≤ |partialU D (partialU D r) p| *|partialV D φ p|+
          3*|partialU D r p| *|partialU D (partialV D φ) p|+
          |partialU D (partialV D r) p| *|partialU D φ p| := by
            grw [abs_add_le,abs_add_le]
            norm_num [abs_mul]
      _ ≤ (C^2+C^3)*C+3*C*C+C*C := by gcongr
      _ = C^3+C^4+4*C^2 := by ring
  constructor
  · rw [abs_neg,abs_div,abs_of_pos (mul_pos (by norm_num) hr0)]
    exact div_le_div₀ hC hrv (by positivity) (by nlinarith)
  · rw [abs_div,abs_neg,abs_of_pos (mul_pos (by norm_num) hr0)]
    exact div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)

/-- Graph node BNC-08#steps-1-3, actual scalar estimate
: the frozen commuted wave equation and
Ray u give the linear characteristic ODE and its bounded source.
Gronwall is applied to the actual phi_uu, including both endpoints.
The inputs are first derivatives and xi-heavy mixed derivatives;
neither a source bound nor a transport equation is assumed. -/
theorem bnc08_second_scalar_transport {Λ C ρ u a b A L : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D))
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hA : 0 ≤ A) (hL : b-a ≤ L)
    (hm : MapsTo (fun v : ℝ => (u,v)) (Icc a b) D)
    (hrows : ∀ v ∈ Icc a b,
      ρ ≤ r (u,v) ∧ |r (u,v)| ≤ C ∧
      |partialU D r (u,v)| ≤ C ∧ |partialV D r (u,v)| ≤ C ∧
      |partialU D φ (u,v)| ≤ C ∧ |partialV D φ (u,v)| ≤ C ∧
      |partialU D (fun q => Real.log (Ω q)) (u,v)| ≤ C ∧
      |partialU D (partialV D φ) (u,v)| ≤ C ∧
      |partialU D (partialV D r) (u,v)| ≤ C)
    (hinit : |partialU D (partialU D φ) (u,a)| ≤ A) :
    ∀ v ∈ Icc a b, |partialU D (partialU D φ) (u,v)| ≤
      gronwallBound A (C/(2*ρ)) ((C^3+C^4+4*C^2)/(2*ρ)) L := by
  let α := fun v => -(partialV D r (u,v)/(2*r (u,v)))
  let β := fun v => -(partialU D (partialU D r) (u,v)*partialV D φ (u,v)+
    3*partialU D r (u,v)*partialU D (partialV D φ) (u,v)+
    partialU D (partialV D r) (u,v)*partialU D φ (u,v))/(2*r (u,v))
  have reg := contDiffOn_partialU (n := 1)
    (contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hs.2.1) hs.2.1
  have hd : ∀ v ∈ Icc a b, HasDerivWithinAt
      (fun v => partialU D (partialU D φ) (u,v))
      (α v*partialU D (partialU D φ) (u,v)+β v) (Icc a b) v := by
    intro v hv
    have hp := hm hv
    have he := GGGou2.wordPartial_eq_canonical hs.2.1 hcl
      [false,true,true] hs.2.2.2.2.1 (by simp) hp
    have he' : partialV D (partialU D (partialU D φ)) (u,v)=
        partialU D (partialU D (partialV D φ)) (u,v) := by
      simpa [GGGou2.wordPartial,Function.iterate_succ_apply] using he
    have hr0 : r (u,v) ≠ 0 := (hρ.trans_le (hrows v hv).1).ne'
    have hder := bnc08_vertical_derivative (reg.differentiableOn one_ne_zero _ hp) hm
    rw [he',bnc08_scalar_transport_identity hs hp hr0] at hder
    convert hder using 1
    dsimp only [α,β]
    ring
  have hb (v : ℝ) (hv : v ∈ Icc a b) :
      |α v| ≤ C/(2*ρ) ∧ |β v| ≤ (C^3+C^4+4*C^2)/(2*ρ) := by
    obtain ⟨hrpos,hr,hru,hrv,hpu,hpv,hwu,hpuv,hruv⟩ := hrows v hv
    exact bnc08_second_scalar_source hs hC hρ (hm hv) hrpos hr hru hrv hpu hpv hwu hpuv hruv
  exact bnc08_transport_bound hA (by positivity) (by positivity) hL hd
    (fun v hv => (hb v hv).1) (fun v hv => (hb v hv).2) hinit

end CriticalCollapse.BnChainC
