module

public import CriticalCollapse.Proofs.Prio8.ClippedEnergyContinuity

@[expose] public section
namespace CriticalCollapse.Prio8
open Set MeasureTheory CentreExt DoubleNull GarfExact Ri211 Ria279 Riabc272

/-- RR-63B-STEPS L129,L137–159 and the F-RIA-2 qualification in
R63B-3: the normalized A1–A3 functionals for the clipped source energy,
with both required 1/8 truncations. -/
noncomputable def clippedBootstrapQ (c seam : ℝ) (D : Set (ℝ × ℝ))
    (Ω r φ : ℝ × ℝ → ℝ) : Fin 3 → (ℝ × ℝ) → ℝ :=
  ![fun p => clippedEnergyAverage D (fun q => φ q-phi c q) seam p /
      (max (radiusAverage D r p) (1/8) * |p.1|^((1-c^2)*(3+2*c^2)/2)),
    fun p => |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)| /
      |p.1|^((2-c^2*(c^2+1))/2),
    fun p => |partialV D r p-1/2| / |p.1|^((2-c^2*(c^2+1))/2)]

/-- Graph node R63B-3, F-RIA-2 (RR-63B-STEPS L129,L137–159):
all three truncated clipped functionals are continuous on a clipped-past-
closed negative-time part of a classical centre-data solution. No A1–A3
or positive outgoing-radius derivative is assumed for this continuity. -/
theorem r63b3_clippedFunctionals_continuous {D S : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c seam : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ)
    (hSD : S ⊆ D) (hD0 : D ⊆ D0)
    (horder : ∀ p ∈ S, p.1 ≤ min p.2 seam)
    (hpast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S) :
    ∀ i, ContinuousOn (clippedBootstrapQ c seam D Ω r φ i) S := by
  have hu (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < 0 :=
    (hD0 (hSD hp)).1.trans_lt (hD0 (hSD hp)).2
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (by have := hs.1; omega : 2 ≤ k+1))
  have hrv := (contDiffOn_partialV (n := 1) hr hs.2.1).continuousOn.mono hSD
  have he := r63b3_clippedEnergyAverage_continuous hs hd hSD hD0 horder hpast
  have hrho : ContinuousOn (radiusAverage D r) S :=
    r63b3_clippedOutgoingAverage_continuous hrv horder hpast
  have hweight (δ : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^δ) S :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_pos.mpr (hu p hp).ne).ne')
  have hwpos (δ : ℝ) (p : ℝ × ℝ) (hp : p ∈ S) : 0 < |p.1|^δ :=
    Real.rpow_pos_of_pos (abs_pos.mpr (hu p hp).ne) δ
  have hmax (x : ℝ) : 0 < max x (1/8 : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hγ : ContinuousOn (gamma c) S :=
    (continuousOn_const.mul (garfExact_lapse_smooth c).2.1.continuousOn).mono (hSD.trans hD0)
  have hγpos (p : ℝ × ℝ) : 0 < gamma c p :=
    mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have h1 := he.div ((hrho.sup continuousOn_const).mul (hweight ((1-c^2)*(3+2*c^2)/2)))
    (fun p hp => (mul_pos (hmax _) (hwpos _ p hp)).ne')
  have h2 := (((hs.2.2.1.continuousOn.mono hSD).div (hrv.sup continuousOn_const)
    (fun p _ => (hmax _).ne')).log
    (fun p hp => (div_pos (hs.2.2.2.2.2.1 p (hSD hp)) (hmax _)).ne')).sub
      (hγ.log (fun p _ => (hγpos p).ne'))
  have h2' := h2.abs.div (hweight ((2-c^2*(c^2+1))/2)) (fun p hp => (hwpos _ p hp).ne')
  have h3 := (hrv.sub (continuousOn_const (c := (1/2:ℝ)))).abs.div
    (hweight ((2-c^2*(c^2+1))/2)) (fun p hp => (hwpos _ p hp).ne')
  intro i
  fin_cases i
  · exact h1
  · exact h2'
  · exact h3

/-- Graph node R63B-3, BS1 on Gamma (RR-63B-STEPS L142–145):
all three clipped, truncated functionals vanish at the normalized centre,
including where the centre meets the outgoing-data seam. -/
theorem r63b3_clippedFunctionals_centre {D : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c seam : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    {t : ℝ} (ht : (t,t) ∈ D) :
    ∀ i, clippedBootstrapQ c seam D Ω r φ i (t,t) = 0 := by
  intro i
  fin_cases i
  · change clippedEnergyAverage D (fun q => φ q-phi c q) seam (t,t)/_ = 0
    rw [r63b3_clippedEnergyAverage_centre hs hd hD0 ht,zero_div]
  · exact riaBc_bs1 hs hd hD0 ht 1
  · exact riaBc_bs1 hs hd hD0 ht 2

end CriticalCollapse.Prio8
