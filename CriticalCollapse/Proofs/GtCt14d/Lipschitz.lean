module

public import CriticalCollapse.Proofs.GtCt14d.Contraction
public import CriticalCollapse.Proofs.GtCt14d.SourceBoundsWide
public import CriticalCollapse.Proofs.GtCt14d.OperatorJets

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Filter Topology Abel Loc4 Loc4b S0R SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.368): changing the data adds a bounded free-solution
term to the contraction estimate. -/
theorem gtCt14Map_difference {Λ t₀ δ M ε : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M) (hε : 0 ≤ ε)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ G Y)
      (ε / 2 + (2 * M + 1) * fC2Norm t₀ δ (fun t => F t - G t)) := by
  have h4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨-, hδM, -, hδC⟩ := delta14_properties h4 hδ14
  obtain ⟨-, hd, -, hmd2⟩ := ball_small_parameters hδ hδM hMF
  have hm : 0 ≤ M := by linarith
  have hC : 0 ≤ sourceConstant M := by linarith [(sourceConstant_bounds hm).1]
  set C := sourceConstant M
  set dF := fC2Norm t₀ δ (fun t => F t - G t)
  have hdF : 0 ≤ dF := fC2Norm_nonneg _ _ _
  obtain ⟨ha, hb, hc, he, hB, hg⟩ := sourceDifferenceBounds_wide hδ hδM hε hF hG hMF hMG hX hY h
  have hh := mapDifferenceJets_of_sources hδ (by linarith) hmd2
    (by positivity : 0 ≤ C * ε) (by positivity : 0 ≤ C * ε)
    (by positivity : 0 ≤ C * ε) (by positivity : 0 ≤ C * ε) hF hG hX hY
    (a := C * ε * (δ / 2)) (b := C * ε) (c := C * ε * (δ / 2) + 2 * M * dF)
    (e := C * ε) (B := C * ε) (g := C * ε)
    (fun p hp => ⟨ha p hp true, ha p hp false⟩)
    (fun p hp => hb p hp false false) hc (fun p hp => ⟨he p hp true, he p hp false⟩) hB hg
  apply hh.mono
  have hs : 2 * C * δ * ε ≤ ε / 2 := by
    have hx := mul_le_mul_of_nonneg_right hδC hε
    dsimp [C]
    nlinarith
  have hp : 0 ≤ C * δ * ε := by positivity
  apply max_le _ (max_le _ _) <;> nlinarith

/-- Graph node GT-CT-14 (proof L.368): passing to a limit of numerical bounds on a fixed jet. -/
theorem jetDist_of_tendsto_bound {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {es : ℕ → ℝ} {e : ℝ}
    (he : Tendsto es atTop (𝓝 e)) : ∀ {n : ℕ}, (∀ k, JetDist n D f g (es k)) → JetDist n D f g e
  | 0, h => fun p hp => ge_of_tendsto he (Eventually.of_forall (fun k => h k p hp))
  | _ + 1, h => ⟨fun p hp => ge_of_tendsto he (Eventually.of_forall (fun k => (h k).1 p hp)),
      jetDist_of_tendsto_bound he (fun k => (h k).2.1),
      jetDist_of_tendsto_bound he (fun k => (h k).2.2)⟩

/-- Graph node GT-CT-14 (proof L.368): the affine contraction inequality implies the
Lipschitz bound, by iteration and a limit of jet bounds. -/
theorem tripleDist_affine_bound {D : Set (ℝ × ℝ)} {X Y : Triple} {E b : ℝ}
    (hE : 0 ≤ E) (hb : 0 ≤ b) (h : TripleDist D X Y E)
    (hstep : ∀ e, 0 ≤ e → TripleDist D X Y e → TripleDist D X Y (e / 2 + b)) :
    TripleDist D X Y (2 * b) := by
  let es : ℕ → ℝ := fun k => E * (1 / 2 : ℝ) ^ k + 2 * b
  have hes : ∀ k, TripleDist D X Y (es k) := by
    intro k
    induction k with
    | zero =>
        apply h.mono
        dsimp [es]
        norm_num
        linarith
    | succ k ih =>
        have he0 : 0 ≤ es k := by dsimp [es]; positivity
        have hh := hstep (es k) he0 ih
        convert hh using 1; dsimp [es]; rw [pow_succ]; ring
  have ht : Tendsto es atTop (𝓝 (2 * b)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [es, mul_zero, zero_add] using (tendsto_const_nhds.mul hp).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * b) atTop (𝓝 (2 * b)))
  exact ⟨jetDist_of_tendsto_bound ht (fun k => (hes k).1),
    jetDist_of_tendsto_bound ht (fun k => (hes k).2.1),
    jetDist_of_tendsto_bound ht (fun k => (hes k).2.2)⟩

/-- Graph node GT-CT-14 (statement L.326, proof L.368): the full C³×C²×C² max-jet
Lipschitz estimate for fixed points associated with different data, with constant `2(2M+1)`.
The sum of the three top-order seminorms consequently has constant `6(2M+1)`. -/
theorem gtCt14_fixedPoint_lipschitz {Λ t₀ δ M : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (hfX : EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ))
    (hfY : EqOn Y.1 (gtCt14Map Λ t₀ δ G Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (gtCt14Map Λ t₀ δ G Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (gtCt14Map Λ t₀ δ G Y).2.2 (deltaJ t₀ δ)) :
    TripleDist (deltaJ t₀ δ) X Y (2 * (2 * M + 1) * fC2Norm t₀ δ (fun t => F t - G t)) := by
  set D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨a, ha⟩ := exists_jetDist (isCompact_deltaJ t₀ δ) hu 3 hX.1.1 hY.1.1
  obtain ⟨b, hb⟩ := exists_jetDist (isCompact_deltaJ t₀ δ) hu 2 hX.1.2.1 hY.1.2.1
  obtain ⟨c, hc⟩ := exists_jetDist (isCompact_deltaJ t₀ δ) hu 2 hX.1.2.2 hY.1.2.2
  have hd : TripleDist D X Y (max a (max b c)) :=
    ⟨ha.mono (le_max_left _ _), hb.mono ((le_max_left _ _).trans (le_max_right _ _)),
      hc.mono ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hp0 : ((0 : ℝ), t₀) ∈ D := ⟨le_rfl, by linarith, by simp, by linarith⟩
  have hE : 0 ≤ max a (max b c) := (abs_nonneg _).trans (hd.1.zero _ hp0)
  have hM0 : 0 ≤ M := ball_M_nonneg hδ hX
  have hdf : 0 ≤ fC2Norm t₀ δ (fun t => F t - G t) := fC2Norm_nonneg _ _ _
  have hh := tripleDist_affine_bound hE
    (by positivity : 0 ≤ (2 * M + 1) * fC2Norm t₀ δ (fun t => F t - G t)) hd
    (fun e he hdist => by
      have hm := gtCt14Map_difference hδ hδ14 he hF hG hMF hMG hX hY hdist
      exact ⟨hm.1.congr hfX.1.symm hfY.1.symm,
        hm.2.1.congr hfX.2.1.symm hfY.2.1.symm,
        hm.2.2.congr hfX.2.2.symm hfY.2.2.symm⟩)
  convert hh using 1; ring

end CriticalCollapse.GtCt14
