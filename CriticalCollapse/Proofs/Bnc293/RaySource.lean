module

public import CriticalCollapse.Proofs.Bnc293.CkLimits

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology YClass

/-- The right-hand side of the outgoing log-lapse Raychaudhuri ODE,
arXiv v1 L.2370–2375. Its derivatives are within [0,H]. -/
noncomputable def coneRaySource (H : ℝ) (r φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (derivWithin (derivWithin r (Icc 0 H)) (Icc 0 H) x +
    r x*(derivWithin φ (Icc 0 H) x*derivWithin φ (Icc 0 H) x))*
    (derivWithin r (Icc 0 H) x)⁻¹

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
convergence in a source C^m norm implies convergence at every lower order. -/
theorem bnc09RpLoc_norm_downgrade {H : ℝ} {k m : ℕ} (hkm : k ≤ m)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ m (f n) (Icc 0 H))
    (hg : ContDiffOn ℝ m g (Icc 0 H))
    (he : Tendsto (fun n => ckNorm m H (f n-g)) atTop (𝓝 0)) :
    Tendsto (fun n => ckNorm k H (f n-g)) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, ckNorm k H (f n-g) ≤ ckNorm m H (f n-g) := by
    filter_upwards [hf] with n hn
    exact ckNorm_mono (hn.sub hg) hkm
  exact squeeze_zero' (Eventually.of_forall (fun n => ckNorm_nonneg)) hb he

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
sums preserve convergence in the actual C^k data norm. -/
theorem bnc09RpLoc_sum_tendsto {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f g : ℕ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ k (f n) (Icc 0 H))
    (hg : ∀ᶠ n in atTop, ContDiffOn ℝ k (g n) (Icc 0 H))
    (hf₀ : ContDiffOn ℝ k f₀ (Icc 0 H)) (hg₀ : ContDiffOn ℝ k g₀ (Icc 0 H))
    (hfe : Tendsto (fun n => ckNorm k H (f n-f₀)) atTop (𝓝 0))
    (hge : Tendsto (fun n => ckNorm k H (g n-g₀)) atTop (𝓝 0)) :
    Tendsto (fun n => ckNorm k H (f n+g n-(f₀+g₀))) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, ckNorm k H (f n+g n-(f₀+g₀)) ≤
      ckNorm k H (f n-f₀)+ckNorm k H (g n-g₀) := by
    filter_upwards [hf,hg] with n hn hgn
    have he : f n+g n-(f₀+g₀) = (f n-f₀)+(g n-g₀) := by
      funext x
      simp only [Pi.sub_apply,Pi.add_apply]
      ring
    rw [he]
    exact bnc09RpLoc_ckNorm_add hH (hn.sub hf₀) (hgn.sub hg₀)
  apply squeeze_zero' (Eventually.of_forall (fun n => ckNorm_nonneg)) hb
  simpa using hfe.add hge

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the Raychaudhuri source is C² for C⁴ radius and C³ scalar data with
the required positive slope. -/
theorem bnc09RpLoc_raySource_regular {H : ℝ} (hH : 0 < H) {r φ : ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (Icc 0 H)) (hφ : ContDiffOn ℝ 3 φ (Icc 0 H))
    (hslope : ∀ x ∈ Icc 0 H, 1/4 ≤ derivWithin r (Icc 0 H) x) :
    ContDiffOn ℝ 2 (coneRaySource H r φ) (Icc 0 H) := by
  have hI := uniqueDiffOn_Icc hH
  have hd : ContDiffOn ℝ 3 (derivWithin r (Icc 0 H)) (Icc 0 H) :=
    hr.derivWithin hI (by norm_num)
  have hdd : ContDiffOn ℝ 2 (derivWithin (derivWithin r (Icc 0 H)) (Icc 0 H)) (Icc 0 H) :=
    hd.derivWithin hI (by norm_num)
  have hp : ContDiffOn ℝ 2 (derivWithin φ (Icc 0 H)) (Icc 0 H) :=
    hφ.derivWithin hI (by norm_num)
  exact (hdd.add ((hr.of_le (by norm_num)).mul (hp.mul hp))).mul
    ((hd.of_le (by norm_num)).inv (fun x hx => by linarith [hslope x hx]))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the exact Raychaudhuri sources converge in C², and the approximating radii
eventually have slope at least 1/4. All source convergence inputs are in
the natural C⁴ radius and C³ scalar norms. -/
theorem bnc09RpLoc_raySource_tendsto {H : ℝ} (hH : 0 < H)
    {r φ : ℕ → ℝ → ℝ} {r₀ φ₀ : ℝ → ℝ}
    (hr : ∀ n, ContDiffOn ℝ 4 (r n) (Icc 0 H))
    (hφ : ∀ n, ContDiffOn ℝ 3 (φ n) (Icc 0 H))
    (hr₀ : ContDiffOn ℝ 4 r₀ (Icc 0 H)) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 H))
    (hSlope : ∀ x ∈ Icc 0 H, 3/8 ≤ derivWithin r₀ (Icc 0 H) x)
    (hre : Tendsto (fun n => ckNorm 4 H (r n-r₀)) atTop (𝓝 0))
    (hφe : Tendsto (fun n => ckNorm 3 H (φ n-φ₀)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, ∀ x ∈ Icc 0 H, 1/4 ≤ derivWithin (r n) (Icc 0 H) x) ∧
    Tendsto (fun n => ckNorm 2 H (coneRaySource H (r n) (φ n)-coneRaySource H r₀ φ₀))
      atTop (𝓝 0) := by
  let I := Icc (0 : ℝ) H
  let d := fun n => derivWithin (r n) I
  let d₀ := derivWithin r₀ I
  let p := fun n => derivWithin (φ n) I
  let p₀ := derivWithin φ₀ I
  let dd := fun n => derivWithin (d n) I
  let dd₀ := derivWithin d₀ I
  have hI := uniqueDiffOn_Icc hH
  have hd (n : ℕ) : ContDiffOn ℝ 3 (d n) I := (hr n).derivWithin hI (by norm_num)
  have hd₀ : ContDiffOn ℝ 3 d₀ I := hr₀.derivWithin hI (by norm_num)
  have hp (n : ℕ) : ContDiffOn ℝ 2 (p n) I := (hφ n).derivWithin hI (by norm_num)
  have hp₀ : ContDiffOn ℝ 2 p₀ I := hφ₀.derivWithin hI (by norm_num)
  have hdd (n : ℕ) : ContDiffOn ℝ 2 (dd n) I := (hd n).derivWithin hI (by norm_num)
  have hdd₀ : ContDiffOn ℝ 2 dd₀ I := hd₀.derivWithin hI (by norm_num)
  have hde : Tendsto (fun n => ckNorm 3 H (d n-d₀)) atTop (𝓝 0) :=
    bnc09RpLoc_derivative_tendsto hH (Eventually.of_forall hr) hr₀ hre
  have hd2e := bnc09RpLoc_norm_downgrade (show 2 ≤ 3 by decide)
    (Eventually.of_forall hd) hd₀ hde
  have hdde : Tendsto (fun n => ckNorm 2 H (dd n-dd₀)) atTop (𝓝 0) :=
    bnc09RpLoc_derivative_tendsto hH (Eventually.of_forall hd) hd₀ hde
  have hpe : Tendsto (fun n => ckNorm 2 H (p n-p₀)) atTop (𝓝 0) :=
    bnc09RpLoc_derivative_tendsto hH (Eventually.of_forall hφ) hφ₀ hφe
  have hr2e := bnc09RpLoc_norm_downgrade (show 2 ≤ 4 by decide)
    (Eventually.of_forall hr) hr₀ hre
  have hd2 (n : ℕ) : ContDiffOn ℝ 2 (d n) I := (hd n).of_le (by norm_num)
  have hd02 : ContDiffOn ℝ 2 d₀ I := hd₀.of_le (by norm_num)
  have hlow := bnc09RpLoc_slope_eventually (Eventually.of_forall hd2) hd02 hSlope hd2e
  have hlow₀ : ∀ x ∈ I, 1/4 ≤ d₀ x := by intro x hx; linarith [hSlope x hx]
  have hive := bnc09RpLoc_reciprocal_tendsto hH (Eventually.of_forall hd2) hd02 hlow hlow₀ hd2e
  have hiv : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (fun x => (d n x)⁻¹) I := by
    filter_upwards [hlow] with n hn
    exact (hd2 n).inv (fun x hx => by linarith [hn x hx])
  have hiv₀ : ContDiffOn ℝ 2 (fun x => (d₀ x)⁻¹) I :=
    hd02.inv (fun x hx => by linarith [hlow₀ x hx])
  have hpp := bnc09RpLoc_product_tendsto hH (Eventually.of_forall hp) (Eventually.of_forall hp)
    hp₀ hp₀ hpe hpe
  have hr2 (n : ℕ) : ContDiffOn ℝ 2 (r n) I := (hr n).of_le (by norm_num)
  have hr02 : ContDiffOn ℝ 2 r₀ I := hr₀.of_le (by norm_num)
  have hrpp := bnc09RpLoc_product_tendsto hH (Eventually.of_forall hr2)
    (Eventually.of_forall (fun n => (hp n).mul (hp n))) hr02 (hp₀.mul hp₀) hr2e hpp
  have hN := bnc09RpLoc_sum_tendsto hH (Eventually.of_forall hdd)
    (Eventually.of_forall (fun n => (hr2 n).mul ((hp n).mul (hp n))))
    hdd₀ (hr02.mul (hp₀.mul hp₀)) hdde hrpp
  have hsrc := bnc09RpLoc_product_tendsto hH
    (Eventually.of_forall (fun n => (hdd n).add ((hr2 n).mul ((hp n).mul (hp n))))) hiv
    (hdd₀.add (hr02.mul (hp₀.mul hp₀))) hiv₀ hN hive
  refine ⟨hlow,?_⟩
  convert hsrc using 1
  funext n
  congr 1

end CriticalCollapse.Bnc293
