module

public import CriticalCollapse.Proofs.Ode.MgW3vNC1
public import CriticalCollapse.Proofs.Gt06b.GT06
public import CriticalCollapse.Proofs.GGGou2.Directional
public import CriticalCollapse.Proofs.GGGou2.Identities

@[expose] public section
namespace CriticalCollapse.MiscSmall
open Set Filter Topology

/-- MASS-GAP L1077: the initial value for the second outgoing derivative,
using the classical within-data-interval second derivative. -/
noncomputable def volterraInitial (R : ℝ) (φd : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1/4 : ℝ) * iteratedDerivWithin 2 φd (Icc 0 R) (v/2)

/-- Graph node MG-W3V#volterra (MASS-GAP L1074–1079): the initial
second derivative is C¹ on the full closed cone, with one-sided endpoints. -/
theorem mgW3v_volterraInitial_regular {R : ℝ} (hR : 0 < R) {φd : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) :
    ContDiffOn ℝ 1 (volterraInitial R φd) (Icc 0 (2*R)) := by
  have h2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 φd (Icc 0 R)) (Icc 0 R) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      (n := 2) (uniqueDiffOn_Icc hR)).mp hf).2
  exact contDiffOn_const.mul (h2.comp (by fun_prop) (by
    intro v hv
    constructor <;> linarith [hv.1,hv.2]))

/-- Graph node MG-W3V#volterra (MASS-GAP L1074–1077): the actual
frozen second outgoing partial on the cone equals the prescribed initial value. -/
theorem mgW3v_volterraInitial_trace {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) {v : ℝ} (hv : v ∈ Icc 0 (2*R)) :
    partialV D (partialV D φ) (0,v) = volterraInitial R φd v := by
  have hsol := hd.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)
  have hQ := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hsol.2.1
  have hJ := uniqueDiffOn_Icc (show (0 : ℝ) < 2*R by linarith [hd.1])
  have hmap : MapsTo (fun t : ℝ => t/2) (Icc 0 (2*R)) (Icc 0 R) := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  have hd1 : ContDiffOn ℝ 2 (derivWithin φd (Icc 0 R)) (Icc 0 R) :=
    ((contDiffOn_succ_iff_derivWithin (n := 2) (uniqueDiffOn_Icc hd.1)).mp hf).2.2
  have ht : HasDerivWithinAt (fun t => derivWithin φd (Icc 0 R) (t/2) / 2)
      (derivWithin (derivWithin φd (Icc 0 R)) (Icc 0 R) (v/2) / 4)
      (Icc 0 (2*R)) v := by
    convert ((hd1.differentiableOn (by norm_num) (v/2) (hmap hv)).hasDerivWithinAt.comp v
      ((hasDerivWithinAt_id v _).div_const 2) hmap).div_const 2 using 1 <;> try simp only [Function.comp_def, id_eq]
    all_goals ring
  have heq : EqOn (fun t => partialV D φ (0,t))
      (fun t => derivWithin φd (Icc 0 R) (t/2) / 2) (Icc 0 (2*R)) :=
    fun t ht => Gt06b.gt06_coneScalarDerivative hd ht
  rw [Gt06b.gt06_partialV_eq_derivWithin_trace (hJ v hv) hQ hv
    (fun t ht => hd.2.2.2.2.1 ⟨rfl,ht⟩)]
  rw [derivWithin_congr heq (heq hv), ht.derivWithin (hJ v hv)]
  simp only [volterraInitial, iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  ring

/-- Graph node MG-W3V#volterra (MASS-GAP L1072–1077): on the
closed off-centre rectangle K, the continuous mixed equation gives the
Volterra equation for the second outgoing partial. The rectangle hypotheses
are exactly Step 0's box geometry; every derivative uses the original D. -/
theorem mgW3v_volterra {k : ℕ} {Λ R U l h : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hU : 0 ≤ U) (hlh : l < h) (hUl : U < l)
    (hK : Icc 0 U ×ˢ Icc l h ⊆ D) {u v : ℝ}
    (hu : u ∈ Icc 0 U) (hv : v ∈ Icc l h) :
    partialV D (partialV D φ) (u,v) = volterraInitial R φd v +
      ∫ s in 0..u, Ode.mgW3vA D r (s,v) * partialV D (partialV D φ) (s,v) +
        Ode.mgW3vS D r φ (s,v) := by
  let K := Icc 0 U ×ˢ Icc l h
  let N := partialU D (partialV D φ)
  let Z := partialV D (partialV D φ)
  have hOff : ∀ p ∈ K, p ∉ centerLine := by
    intro p hp he
    change p.1 = p.2 at he
    linarith [hp.1.2,hp.2.1]
  have hNC := Ode.mgW3v_NC1 hd (K := D \ centerLine) sdiff_subset (fun p hp => hp.2)
  have hNreg : ContDiffOn ℝ 1 N (D \ centerLine) :=
    hNC.2.1.congr (fun p hp => hNC.1 p hp)
  have hsol := hd.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)
  have hQ : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV hφ2 hsol.2.1
  have hNdiff : ∀ p ∈ K, DifferentiableWithinAt ℝ N D p := by
    intro p hp
    apply (hNreg.differentiableOn (by norm_num) p ⟨hK hp,hOff p hp⟩).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin]
    exact ⟨centerLineᶜ, (isClosed_eq continuous_fst continuous_snd).isOpen_compl,
      hOff p hp, fun q hq => ⟨hq.2,hq.1⟩⟩
  have hZ : ContinuousOn Z K :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hQ) hsol.2.1).continuousOn.mono hK
  have hKoff : K ⊆ D \ centerLine := fun p hp => ⟨hK hp,hOff p hp⟩
  have hcontN : ContinuousOn N K := hNreg.continuousOn.mono hKoff
  have hcontV : ContinuousOn (fun p => Ode.mgW3vA D r p * Z p + Ode.mgW3vS D r φ p) K :=
    ((hNC.2.2.1.continuousOn.mono hKoff).mul hZ).add
      (hNC.2.2.2.1.continuousOn.mono hKoff)
  have hsch := Calc.b0Schwarz_mixedPartials ordConnected_Icc ordConnected_Icc
    ⟨l,⟨le_rfl,hlh.le⟩,h,⟨hlh.le,le_rfl⟩,hlh.ne⟩ (hQ.continuousOn.mono hK) hcontN hZ hcontV
    (fun p hp => by
      simpa only [Function.comp_def, id_eq, N, partialU] using
        (hQ.differentiableOn (by norm_num) p (hK hp)).hasFDerivWithinAt.comp_hasDerivWithinAt
          p.1 ((hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2))
          (fun s hs => hK ⟨hs,hp.2⟩))
    (fun p hp => by
      simpa only [Function.comp_def, id_eq, Z, partialV] using
        (hQ.differentiableOn (by norm_num) p (hK hp)).hasFDerivWithinAt.comp_hasDerivWithinAt
          p.2 ((hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _))
          (fun t ht => hK ⟨hp.1,ht⟩))
    (fun p hp => by
      have hh := (hNdiff p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
        ((hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _))
        (fun t ht => hK ⟨hp.1,ht⟩)
      change HasDerivWithinAt _ (partialV D N p) _ _ at hh
      rw [hNC.2.2.2.2 p (hKoff hp)] at hh
      exact hh)
  have hsub : uIcc 0 u ⊆ Icc 0 U := by
    rw [uIcc_of_le hu.1]
    exact Icc_subset_Icc le_rfl hu.2
  have hftc := GGGou.ftc_uIcc (f := fun s => Z (s,v))
    (f' := fun s => Ode.mgW3vA D r (s,v) * Z (s,v) + Ode.mgW3vS D r φ (s,v))
    (fun s hs => (hsch (s,v) ⟨hsub hs,hv⟩).mono hsub)
    (hcontV.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hsub hs,hv⟩))
  have hvcone : v ∈ Icc 0 (2*R) := by
    have hx := hd.2.1 (hK (show (0,v) ∈ Icc 0 U ×ˢ Icc l h from ⟨⟨le_rfl,hU⟩,hv⟩))
    exact ⟨by linarith [hv.1],hx.2.2⟩
  simpa only [Z, mgW3v_volterraInitial_trace hd hf hvcone] using hftc

end CriticalCollapse.MiscSmall
