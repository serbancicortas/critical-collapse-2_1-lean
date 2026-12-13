module

public import CriticalCollapse.Proofs.Riabc272.Averages
public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.Ap263.Basic

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set MeasureTheory CentreExt DoubleNull GarfExact Ri211

/--: e_1, the sum of the two affine-segment
averages of squared scalar-error derivatives, with its continuous centre value. -/
noncomputable def energyAverage (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  averageV (fun q => (partialV D f q)^2) p +
    averageU (fun q => (partialU D f q)^2) p

/--: rho-hat, represented by the outgoing average
of the within-domain radius derivative, including on Gamma. -/
noncomputable def radiusAverage (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := averageV (partialV D r) p

/-- and F-RIA-2: the three source bootstrap
functionals, with the required 1/8 truncations. The scalar error is phi-phi_G;
delta1=(1-c²)(3+2c²)/2 and delta2=delta3=(2-c²(c²+1))/2. -/
noncomputable def bootstrapQ (c : ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) : Fin 3 → (ℝ × ℝ) → ℝ :=
  ![fun p => energyAverage D (fun q => φ q-phi c q) p /
      (max (radiusAverage D r p) (1/8) * |p.1|^((1-c^2)*(3+2*c^2)/2)),
    fun p => |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)| /
      |p.1|^((2-c^2*(c^2+1))/2),
    fun p => |partialV D r p-1/2| / |p.1|^((2-c^2*(c^2+1))/2)]

/-- Graph node RIA-BC, continuous functionals:
all three truncated functionals are continuous within any triangle-closed
part of the negative-time domain of a classical solution. -/
theorem riaBc_functionals_continuous {D S : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hSD : S ⊆ D) (hD0 : D ⊆ D0)
    (hpast : ∀ p ∈ S, centreTriangle p.1 p.2 ⊆ S) :
    ∀ i, ContinuousOn (bootstrapQ c D Ω r φ i) S := by
  have hS0 : S ⊆ D0 := hSD.trans hD0
  have horder : ∀ p ∈ S, p.1 ≤ p.2 := fun p hp => (hS0 hp).1
  have hu : ∀ p ∈ S, p.1 < 0 := fun p hp => (hS0 hp).1.trans_lt (hS0 hp).2
  have hk : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hUD : UniqueDiffOn ℝ D := hs.2.1
  have hf : ContDiffOn ℝ 2 (fun q => φ q-phi c q) D :=
    (hs.2.2.2.2.1.of_le hk).sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
  have hpg := (contDiffOn_partialV (n := 1) hf hUD).continuousOn.mono hSD
  have hpu := (contDiffOn_partialU (n := 1) hf hUD).continuousOn.mono hSD
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by exact_mod_cast (by have := hs.1; omega : 2 ≤ k+1))
  have hrv := (contDiffOn_partialV (n := 1) hr hUD).continuousOn.mono hSD
  have he : ContinuousOn (energyAverage D (fun q => φ q-phi c q)) S :=
    (riaBc_averageV_continuous (hpg.pow 2) horder hpast).add
      (riaBc_averageU_continuous (hpu.pow 2) horder hpast)
  have hrho : ContinuousOn (radiusAverage D r) S := riaBc_averageV_continuous hrv horder hpast
  have hweight (δ : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^δ) S :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_pos.mpr (hu p hp).ne).ne')
  have hwpos (δ : ℝ) (p : ℝ × ℝ) (hp : p ∈ S) : 0 < |p.1|^δ :=
    Real.rpow_pos_of_pos (abs_pos.mpr (hu p hp).ne) δ
  have hmax (x : ℝ) : 0 < max x (1/8 : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hγ : ContinuousOn (gamma c) S :=
    (continuousOn_const.mul (garfExact_lapse_smooth c).2.1.continuousOn).mono hS0
  have hγpos (p : ℝ × ℝ) : 0 < gamma c p := mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have h1 := he.div ((hrho.sup continuousOn_const).mul (hweight ((1-c^2)*(3+2*c^2)/2)))
    (fun p hp => (mul_pos (hmax _) (hwpos _ p hp)).ne')
  have h2 := (((hs.2.2.1.continuousOn.mono hSD).div (hrv.sup continuousOn_const)
    (fun p _ => (hmax _).ne')).log
    (fun p hp => (div_pos (hs.2.2.2.2.2.1 p (hSD hp)) (hmax _)).ne')).sub
      (hγ.log (fun p _ => (hγpos p).ne'))
  have h2' := h2.abs.div (hweight ((2-c^2*(c^2+1))/2)) (fun p hp => (hwpos _ p hp).ne')
  have h3 := (hrv.sub (continuousOn_const (c := (1/2:ℝ)))).abs.div (hweight ((2-c^2*(c^2+1))/2))
    (fun p hp => (hwpos _ p hp).ne')
  intro i
  fin_cases i
  · exact h1
  · exact h2'
  · exact h3

end CriticalCollapse.Riabc272
