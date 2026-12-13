module

public import CriticalCollapse.Proofs.Bnc293.RayJets
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology Asymptotics

/-- The cutoff cone datum,:
f_c(y)-chi(y/rho)(f_c(y)-f_S(y)). -/
noncomputable def coneCutoffApprox (χ : ℝ → ℝ) (ρ : ℝ) (f s : ℝ → ℝ) (y : ℝ) : ℝ :=
  f y - χ (y/ρ) * (f y-s y)

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the cutoff datum is exactly the reference datum near the vertex. -/
theorem bnc09RpLoc_cutoff_near {χ f s : ℝ → ℝ} {ρ y : ℝ} (hρ : 0 < ρ)
    (hχ : ∀ z ∈ Icc (0 : ℝ) 1, χ z = 1) (hy : y ∈ Icc (0 : ℝ) ρ) :
    coneCutoffApprox χ ρ f s y = s y := by
  have hz : y/ρ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy.1 hρ.le, (div_le_one hρ).2 hy.2⟩
  simp [coneCutoffApprox, hχ _ hz]

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the original datum is unchanged outside the shrinking cutoff interval. -/
theorem bnc09RpLoc_cutoff_far {χ f s : ℝ → ℝ} {ρ y : ℝ} (hρ : 0 < ρ)
    (hχ : ∀ z ≥ (2 : ℝ), χ z = 0) (hy : 2*ρ ≤ y) :
    coneCutoffApprox χ ρ f s y = f y := by
  have hz : 2 ≤ y/ρ := (le_div_iff₀ hρ).2 hy
  simp [coneCutoffApprox, hχ _ hz]

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the cutoff preserves the classical within-interval regularity order. -/
theorem bnc09RpLoc_cutoff_contDiffOn {χ f s : ℝ → ℝ} {ρ H : ℝ} {k : ℕ}
    (hχ : ContDiff ℝ k χ) (hf : ContDiffOn ℝ k f (Icc 0 H))
    (hs : ContDiffOn ℝ k s (Icc 0 H)) :
    ContDiffOn ℝ k (coneCutoffApprox χ ρ f s) (Icc 0 H) := by
  unfold coneCutoffApprox
  exact hf.sub ((hχ.comp_contDiffOn (contDiffOn_id.div_const ρ)).mul (hf.sub hs))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
iterated within-interval differentiation consumes exactly the indicated orders. -/
theorem bnc09RpLoc_iterated_regular {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (m j : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (m+j : ℕ) f I) :
    ContDiffOn ℝ m (iteratedDerivWithin j f I) I := by
  induction j generalizing f with
  | zero => simpa using hf
  | succ j ih =>
    rw [iteratedDerivWithin_succ']
    exact ih (hf.derivWithin hI (by exact_mod_cast (show m+j+1 ≤ m+(j+1) by omega)))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
when all the jets through order k vanish at the vertex, its Taylor polynomial
of that order is identically zero. -/
theorem bnc09RpLoc_zero_taylor {I : Set ℝ} {f : ℝ → ℝ} (k : ℕ)
    (hz : ∀ j ≤ k, iteratedDerivWithin j f I 0 = 0) (x : ℝ) :
    taylorWithinEval f k I 0 x = 0 := by
  induction k with
  | zero => simpa using hz 0 le_rfl
  | succ k ih =>
    rw [taylorWithinEval_succ, ih (fun j hj => hz j (by omega)), hz (k+1) le_rfl]
    simp

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the exact zero-jet condition gives the little-o Taylor remainder needed when
differentiating the shrinking cutoff. No extra derivative is assumed. -/
theorem bnc09RpLoc_zero_jet_littleO {H : ℝ} (hH : 0 < H) {k j : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 H)) (hj : j ≤ k)
    (hz : ∀ i ≤ k, iteratedDerivWithin i f (Icc 0 H) 0 = 0) :
    (fun x => iteratedDerivWithin j f (Icc 0 H) x) =o[𝓝[Icc 0 H] 0]
      (fun x => x^(k-j)) := by
  have hreg : ContDiffOn ℝ (k-j : ℕ) (iteratedDerivWithin j f (Icc 0 H)) (Icc 0 H) :=
    bnc09RpLoc_iterated_regular (uniqueDiffOn_Icc hH) (k-j) j
      (by simpa only [Nat.sub_add_cancel hj] using hf)
  have hzero : ∀ i ≤ k-j,
      iteratedDerivWithin i (iteratedDerivWithin j f (Icc 0 H)) (Icc 0 H) 0 = 0 := by
    intro i hi
    rw [bn06_iteratedDerivWithin_add]
    exact hz (i+j) (by omega)
  have he := taylor_isLittleO (convex_Icc (0 : ℝ) H)
    (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) hreg
  simpa only [bnc09RpLoc_zero_taylor (k-j) hzero, sub_zero] using he

end CriticalCollapse.Bnc293
