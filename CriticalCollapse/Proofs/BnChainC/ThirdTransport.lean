module

public import CriticalCollapse.Proofs.BnChainC.Transport
public import CriticalCollapse.Proofs.Bnc04b.Commutation
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc04b

/-- Graph node BNC-08#step-4, scalar source: the actual order-three scalar transport
source involves only the already obtained second scalar and third
radius jets, and the commuted lower wave equation. -/
theorem bnc08_third_scalar_source_bound {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hru : |partialU D r p| ≤ C)
    (hr2 : |partialU D (partialU D r) p| ≤ C)
    (hr3 : |partialU D (partialU D (partialU D r)) p| ≤ C)
    (hruv : |partialU D (partialV D r) p| ≤ C)
    (hruuv : |partialU D (partialU D (partialV D r)) p| ≤ C)
    (hpu : |partialU D φ p| ≤ C) (hpv : |partialV D φ p| ≤ C)
    (hp2 : |partialU D (partialU D φ) p| ≤ C)
    (hm : |partialU D (partialV D φ) p| ≤ C)
    (hum : |partialU D (partialU D (partialV D φ)) p| ≤ C) :
    |-5*partialU D r p*partialU D (partialU D (partialV D φ)) p+
      thirdSource20 D r φ p| ≤ 13*C^2 := by
  unfold thirdSource20
  calc
    _ ≤ 5*|partialU D r p| * |partialU D (partialU D (partialV D φ)) p|+
        4*|partialU D (partialU D r) p| * |partialU D (partialV D φ) p|+
        2*|partialU D (partialV D r) p| * |partialU D (partialU D φ) p|+
        |partialU D (partialU D (partialU D r)) p| * |partialV D φ p|+
        |partialU D (partialU D (partialV D r)) p| * |partialU D φ p| := by
      grw [abs_add_le,abs_sub,abs_sub,abs_sub]
      norm_num [abs_mul]
      ring_nf
      exact le_rfl
    _ ≤ 5*C*C+4*C*C+2*C*C+C*C+C*C := by gcongr
    _ = 13*C^2 := by ring

/-- Graph node BNC-08#step-4, actual scalar Gronwall estimate
: the order-three transport equation is
derived from the frozen solution by the landed Schwarz–Peano and
commutation theorem. The assumed field rows are lower-order
outputs of steps 1–3; no fourth scalar regularity or order-three
scalar transport equation is added. -/
theorem bnc08_third_scalar_rectangle {Λ a b c d u C ρ A L : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hu : u ∈ Icc a b)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hA : 0 ≤ A) (hL : d-c ≤ L)
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc c d) Ω r φ)
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 < r p)
    (hrows : ∀ v ∈ Icc c d,
      ρ ≤ r (u,v) ∧ |partialV (Icc a b ×ˢ Icc c d) r (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) r (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d) r) (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d)
        (partialU (Icc a b ×ˢ Icc c d) r)) (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) r) (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d)
        (partialV (Icc a b ×ˢ Icc c d) r)) (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) φ (u,v)| ≤ C ∧
      |partialV (Icc a b ×ˢ Icc c d) φ (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d) φ) (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) φ) (u,v)| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d)
        (partialV (Icc a b ×ˢ Icc c d) φ)) (u,v)| ≤ C)
    (hinit : |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d)
      (partialU (Icc a b ×ˢ Icc c d) φ)) (u,c)| ≤ A) :
    ∀ v ∈ Icc c d,
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d)
        (partialU (Icc a b ×ˢ Icc c d) φ)) (u,v)| ≤
      gronwallBound A (C/(2*ρ)) (13*C^2/(2*ρ)) L := by
  let D := Icc a b ×ˢ Icc c d
  let α := fun v => -(partialV D r (u,v)/(2*r (u,v)))
  let β := fun v => (-5*partialU D r (u,v)*partialU D (partialU D (partialV D φ)) (u,v)+
    thirdSource20 D r φ (u,v))/(2*r (u,v))
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc c d).Nontrivial := ⟨c,⟨le_rfl,hcd.le⟩,d,⟨hcd.le,le_rfl⟩,hcd.ne⟩
  have hwave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p+
      partialU D r p*partialV D φ p+partialV D r p*partialU D φ p=0 := by
    intro p hp
    linarith [(hs.2.2.2.2.2.2 p hp).1]
  have hd : ∀ v ∈ Icc c d, HasDerivWithinAt
      (fun v => partialU D (partialU D (partialU D φ)) (u,v))
      (α v*partialU D (partialU D (partialU D φ)) (u,v)+β v) (Icc c d) v := by
    intro v hv
    have he := (bnc0904_transport_derivatives ordConnected_Icc ordConnected_Icc hIn hJn
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1 hrpos hwave (p := (u,v)) ⟨hu,hv⟩).2.2.2
    dsimp only at he
    convert he using 1
    dsimp only [D,α,β]
    ring
  have hbounds (v : ℝ) (hv : v ∈ Icc c d) :
      |α v| ≤ C/(2*ρ) ∧ |β v| ≤ 13*C^2/(2*ρ) := by
    obtain ⟨hrρ,hrv,hru,hr2,hr3,hruv,hruuv,hpu,hpv,hp2,hm,hum⟩ := hrows v hv
    have hr0 : 0 < r (u,v) := hρ.trans_le hrρ
    constructor
    · dsimp only [α]
      rw [abs_neg,abs_div,abs_of_pos (mul_pos (by norm_num) hr0)]
      exact div_le_div₀ hC hrv (by positivity) (by nlinarith)
    · dsimp only [β]
      rw [abs_div,abs_of_pos (mul_pos (by norm_num) hr0)]
      exact div_le_div₀ (by positivity)
        (bnc08_third_scalar_source_bound hC hru hr2 hr3 hruv hruuv hpu hpv hp2 hm hum)
        (by positivity) (by nlinarith)
  exact bnc08_transport_bound hA (by positivity) (by positivity) hL hd
    (fun v hv => (hbounds v hv).1) (fun v hv => (hbounds v hv).2) hinit

/-- Graph node BNC-08#step-4, twice-commuted lapse source
: the actual source for the third pure-u
lapse jet contains scalar jets of order at most three. -/
theorem bnc08_third_lapse_source {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (Ode4.bn08LogSource Λ D Ω φ)) p =
      -(partialU D (partialU D (partialU D φ)) p*partialV D φ p+
        2*partialU D (partialU D φ) p*partialU D (partialV D φ) p+
        partialU D φ p*partialU D (partialU D (partialV D φ)) p)+
        Λ/2*partialU D (partialU D Ω) p := by
  have hD := hs.2.1
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hD
  have hΩ : ContDiffOn ℝ 2 Ω D := hs.2.2.1.of_le (by norm_num)
  have he : EqOn (Ode4.bn08LogSource Λ D Ω φ)
      (fun q => (-1)*(partialU D φ q*partialV D φ q)+(Λ/2)*Ω q) D := by
    intro q _
    dsimp only [Ode4.bn08LogSource]
    ring
  have ht := Ode4.jetPartial_congr (fun q hq => Ode4.jetPartial_congr he hq (1,0)) hp (1,0)
  rw [Ode4.jetPartial_second_add (contDiffOn_const.mul (hP.mul hQ))
      (contDiffOn_const.mul hΩ) hD hp (1,0) (1,0),
    Ode4.jetPartial_second_const_mul ((hP.mul hQ).differentiableOn (by norm_num))
      ((Ode4.contDiffOn_jetPartial (n := 1) (hP.mul hQ) hD (1,0)).differentiableOn one_ne_zero p hp)
      hD hp (1,0) (-1),
    Ode4.jetPartial_second_const_mul (hΩ.differentiableOn (by norm_num))
      ((Ode4.contDiffOn_jetPartial (n := 1) hΩ hD (1,0)).differentiableOn one_ne_zero p hp)
      hD hp (1,0) (Λ/2),
    Ode4.jetPartial_second_mul hP hQ hD hp (1,0) (1,0)] at ht
  change partialU D (partialU D (Ode4.bn08LogSource Λ D Ω φ)) p = _ at ht
  change partialU D (partialU D (Ode4.bn08LogSource Λ D Ω φ)) p = _
  dsimp only [Ode4.jetPartial] at ht
  change partialU D (partialU D (Ode4.bn08LogSource Λ D Ω φ)) p =
    (-1)*(partialU D (partialU D (partialU D φ)) p*partialV D φ p+
      partialU D (partialU D φ) p*partialU D (partialV D φ) p+
      partialU D (partialU D φ) p*partialU D (partialV D φ) p+
      partialU D φ p*partialU D (partialU D (partialV D φ)) p)+
      (Λ/2)*partialU D (partialU D Ω) p at ht
  linear_combination ht

/-- Graph node BNC-08#step-4, actual third lapse estimate
: Schwarz–Peano supplies the transverse
derivative at exactly C3. The derived source is integrated from the
near-centre edge, whose initial value is derived in HigherCentreLapse.
The scalar third derivative is the output of the preceding scalar
transport step, rather than a derivative of higher order. -/
theorem bnc08_third_lapse_rectangle {Λ a b c d u C A L : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hu : u ∈ Icc a b)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hL : d-c ≤ L)
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc c d) Ω r φ)
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 < r p)
    (hrows : ∀ p ∈ Icc a b ×ˢ Icc c d,
      |partialU (Icc a b ×ˢ Icc c d) φ p| ≤ C ∧
      |partialV (Icc a b ×ˢ Icc c d) φ p| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d) φ) p| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialV (Icc a b ×ˢ Icc c d) φ) p| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d)
        (partialU (Icc a b ×ˢ Icc c d) φ)) p| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d)
        (partialV (Icc a b ×ˢ Icc c d) φ)) p| ≤ C ∧
      |partialU (Icc a b ×ˢ Icc c d) (partialU (Icc a b ×ˢ Icc c d) Ω) p| ≤ C)
    (hinit : |((partialU (Icc a b ×ˢ Icc c d))^[3]
      (fun p => Real.log (Ω p))) (u,c)| ≤ A) :
    ∀ v ∈ Icc c d,
      |((partialU (Icc a b ×ˢ Icc c d))^[3] (fun p => Real.log (Ω p))) (u,v)| ≤
        A+(4*C^2+|Λ|/2*C)*L := by
  let D := Icc a b ×ˢ Icc c d
  let ω := fun p => Real.log (Ω p)
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc c d).Nontrivial := ⟨c,⟨le_rfl,hcd.le⟩,d,⟨hcd.le,le_rfl⟩,hcd.ne⟩
  have hcl := (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc hIn hJn).2
  have cω : ContDiffOn ℝ 3 ω D := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  obtain ⟨_,cH,_,_,heH,_⟩ := auxiliarySources hs hrpos
  have base : ∀ p ∈ D, HasDerivWithinAt (fun v => partialU D ω (p.1,v))
      (Ode4.bn08LogSource Λ D Ω φ p) (Icc c d) p.2 := by
    intro p hp
    have he := Calc.hasDerivWithinAt_slice_partialV hp.1
      ((DoubleNull.contDiffOn_partialU (n := 2) cω hs.2.1).differentiableOn (by norm_num) p hp)
    change HasDerivWithinAt _ (partialV D (partialU D ω) p) _ _ at he
    rw [Calc.partialV_partialU_comm hs.2.1 hcl (cω.of_le (by norm_num)) hp,heH hp] at he
    exact he
  have hd := GGGou2.pureU_mixed_derivative ordConnected_Icc ordConnected_Icc hIn hs.2.1
    2 cω cH base
  have hb (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialU D (Ode4.bn08LogSource Λ D Ω φ)) p| ≤ 4*C^2+|Λ|/2*C := by
    obtain ⟨hpu,hpv,hpuu,hpuv,hpuuu,hpuuv,hΩuu⟩ := hrows p hp
    rw [bnc08_third_lapse_source hs hp]
    calc
      _ ≤ |partialU D (partialU D (partialU D φ)) p| * |partialV D φ p|+
          2*|partialU D (partialU D φ) p| * |partialU D (partialV D φ) p|+
          |partialU D φ p| * |partialU D (partialU D (partialV D φ)) p|+
          |Λ|/2*|partialU D (partialU D Ω) p| := by
        grw [abs_add_le,abs_neg,abs_add_le,abs_add_le]
        norm_num [abs_mul,abs_div,D]
      _ ≤ C*C+2*C*C+C*C+|Λ|/2*C := by gcongr
      _ = 4*C^2+|Λ|/2*C := by ring
  have hder : ∀ v ∈ Icc c d, HasDerivWithinAt
      (fun v => ((partialU D)^[3] ω) (u,v))
      (0*((partialU D)^[3] ω) (u,v)+partialU D (partialU D (Ode4.bn08LogSource Λ D Ω φ)) (u,v))
      (Icc c d) v := by
    intro v hv
    simpa only [zero_mul,zero_add,Function.iterate_succ_apply,Function.iterate_zero,id_eq]
      using hd (u,v) ⟨hu,hv⟩
  have he := bnc08_transport_bound hA (by norm_num : (0:ℝ) ≤ 0) (by positivity) hL hder
    (fun _ _ => by norm_num) (fun v hv => hb (u,v) ⟨hu,hv⟩) hinit
  simpa only [gronwallBound_K0] using he

end CriticalCollapse.BnChainC
