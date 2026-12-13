module

public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.Ren227.Taylor
public import CriticalCollapse.Proofs.RrChainB.CurveGarfinkleChartBounds
public import CriticalCollapse.Proofs.RrChainB.CurveGarfinkleJets

@[expose] public section

namespace CriticalCollapse.Cond

open Filter Set RrChainB
open scoped Topology

private theorem matchingModel_contDiffOn {m : ℝ} :
    ContDiffOn ℝ (3 : ℕ)
      (fun q : ℝ × ℝ => Real.log (1 + |q.2|^m * |q.1|^(-(1/2):ℝ)))
      (Iio 0 ×ˢ Iio 0) := by
  have hp (e : ℝ) : ContDiffOn ℝ (3 : ℕ) (fun x : ℝ => |x|^e) (Iio 0) := by
    have hneg : ContDiffOn ℝ (3 : ℕ) (fun x : ℝ => (-x)^e) (Iio 0) := by
      intro x hx
      exact ((Real.contDiffAt_rpow_const_of_ne (p := e)
        (neg_ne_zero.mpr (show x < 0 from hx).ne)).comp x contDiffAt_id.neg).contDiffWithinAt
    exact hneg.congr (fun x hx => by rw [abs_of_neg (show x < 0 from hx)])
  have hF : ContDiffOn ℝ (3 : ℕ) (fun q : ℝ × ℝ => |q.1|^(-(1/2):ℝ))
      (Iio 0 ×ˢ Iio 0) :=
    (hp _).comp contDiffOn_fst (fun _ hq => hq.1)
  have hS : ContDiffOn ℝ (3 : ℕ) (fun q : ℝ × ℝ => |q.2|^m)
      (Iio 0 ×ˢ Iio 0) :=
    (hp _).comp contDiffOn_snd (fun _ hq => hq.2)
  exact (contDiffOn_const.add (hS.mul hF)).log (fun q _ => (show
    0 < 1 + |q.2|^m * |q.1|^(-(1/2):ℝ) by positivity).ne')

/-- The Garfinkle leading term in the audited RR-F1-CH matching row
has a joint continuous trace for negative incoming and outgoing
coordinates. The outgoing derivatives use the entire negative ray. -/
theorem rrF1Ch_matchingLead_continuousOn (d m : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => 4*d^2*iteratedDerivWithin 3
      (fun w => Real.log (1+|w|^m*|q.1|^(-(1/2):ℝ))) (Iio 0) q.2)
      (Iio 0 ×ˢ Iio 0) := by
  let N : Set (ℝ × ℝ) := Iio 0 ×ˢ Iio 0
  let f := fun q : ℝ × ℝ => Real.log (1+|q.2|^m*|q.1|^(-(1/2):ℝ))
  have hNeg : UniqueDiffOn ℝ (Iio (0 : ℝ)) := isOpen_Iio.uniqueDiffOn
  have hN : UniqueDiffOn ℝ N := hNeg.prod hNeg
  have hf : ContDiffOn ℝ (3 : ℕ) f N := matchingModel_contDiffOn
  have h := (Calc.contDiffOn_iterate_partialV hN 3 0 (by simpa using hf)).continuousOn
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => 4*d^2) N := continuousOn_const
  refine (hconst.mul h).congr ?_
  intro q hq
  have hMaps : MapsTo (fun w => (q.1,w)) (Iio 0) N :=
    fun _ hw => ⟨hq.1, hw⟩
  exact congrArg (4*d^2 * ·)
    (P66ExtA.sourceSlice_partialV_jets hN hNeg hMaps hf 3 le_rfl q.2 hq.2)

/-- Sharp matching-curve estimates for the first three corrected lapse
jets pass to a seam trace using the corrected solution on the
closed side. The third order estimate retains the same Garfinkle
term and the same coefficient at the limit. -/
theorem rrF1Ch_matchingBounds_of_closure
    {D : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ} {p : ℝ → ℝ × ℝ} {V H : ℝ → ℝ}
    {s C d m : ℝ} {A U : Set ℝ} (hs : s ∈ U) (hSub : A ⊆ U)
    (hClosure : s ∈ closure A)
    (hD : UniqueDiffOn ℝ D) (hL : ContDiffOn ℝ (3 : ℕ) L D)
    (hp : MapsTo p U D) (hpc : ContinuousOn p U)
    (hneg : ∀ u ∈ U, u < 0 ∧ V u < 0)
    (hV : ContinuousOn V U) (hH : ContinuousOn (H ∘ V) U) :
    let M := fun u w => Real.log (1+|w|^m*|u|^(-(1/2):ℝ))
    let lead := fun u => 4*d^2*iteratedDerivWithin 3 (M u) (Iio 0) (V u)
    let bounds := fun u =>
      |partialV D L (p u)| ≤ C*|V u|^(m-1)*|u|^(-(1/2):ℝ) ∧
      |partialV D (partialV D L) (p u)| ≤ C*|V u|^(m-2)*|u|^(-(1/2):ℝ) ∧
      |((partialV D)^[3] L) (p u)-Real.exp (-3*H (V u))*lead u| ≤
        C*|V u|^(m-2)*|u|^(-(1/2):ℝ)
    (∀ u ∈ A, bounds u) → bounds s := by
  intro M lead bounds hOpen
  let l := 𝓝[A] s
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClosure
  have hEvent : ∀ᶠ u in l, u ∈ A := self_mem_nhdsWithin
  have tp : Tendsto p l (𝓝[D] p s) := ((hpc s hs).mono hSub).tendsto_nhdsWithin
    (hp.mono_left hSub)
  have tjet (k : ℕ) (hk : k ≤ 3) :
      Tendsto (fun u => ((partialV D)^[k] L) (p u)) l (𝓝 (((partialV D)^[k] L) (p s))) := by
    have hk' : (k : WithTop ℕ∞) ≤ (3 : ℕ) := by exact_mod_cast hk
    have hc := (Calc.contDiffOn_iterate_partialV hD k 0
      (by simpa using hL.of_le hk')).continuousOn
    exact ((hc _ (hp hs)).tendsto.comp tp)
  have tmodel : Tendsto lead l (𝓝 (lead s)) := by
    have hc := (rrF1Ch_matchingLead_continuousOn d m).comp
      (continuousOn_id.prodMk hV) (fun u hu => hneg u hu)
    exact ((hc s hs).mono hSub).tendsto
  have tExp : Tendsto (fun u => Real.exp (-3*H (V u))) l (𝓝 (Real.exp (-3*H (V s)))) :=
    by simpa only [← Real.exp_eq_exp_ℝ, Function.comp_apply] using
      (((hH s hs).mono hSub).tendsto.const_mul (-3)).exp
  have tV := ((hV s hs).mono hSub).tendsto
  have tU : Tendsto (id : ℝ → ℝ) l (𝓝 s) := nhdsWithin_le_nhds
  have tWeight (j : ℝ) : Tendsto (fun u => C*|V u|^(m-j)*|u|^(-(1/2):ℝ)) l
      (𝓝 (C*|V s|^(m-j)*|s|^(-(1/2):ℝ))) :=
    ((tV.abs.rpow_const (Or.inl (abs_pos.mpr (hneg s hs).2.ne).ne')).const_mul C).mul
      (tU.abs.rpow_const (Or.inl (abs_pos.mpr (hneg s hs).1.ne).ne'))
  have tFirst : Tendsto (fun u => partialV D L (p u)) l (𝓝 (partialV D L (p s))) :=
    tjet 1 (by decide)
  have tSecond : Tendsto (fun u => partialV D (partialV D L) (p u)) l
      (𝓝 (partialV D (partialV D L) (p s))) := tjet 2 (by decide)
  exact ⟨le_of_tendsto_of_tendsto tFirst.abs (tWeight 1)
      (hEvent.mono fun u hu => (hOpen u hu).1),
    le_of_tendsto_of_tendsto tSecond.abs (tWeight 2)
      (hEvent.mono fun u hu => (hOpen u hu).2.1),
    le_of_tendsto_of_tendsto ((tjet 3 le_rfl).sub (tExp.mul tmodel)).abs (tWeight 2)
      (hEvent.mono fun u hu => (hOpen u hu).2.2)⟩

/-- The unscaled leading term has the one-power-lower Garfinkle
bound on the full negative ray, including when the physical point
is on the diagonal of the covered mixed domain. -/
theorem rrF1Ch_matchingLead_bound {u v d m N : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hd : |d| ≤ 1) (hm : 1 ≤ m) (hmN : m ≤ N) :
    let V := -|v|^(1/(2*m))
    let M := fun w => Real.log (1 + |w|^m * |u|^(-(1/2):ℝ))
    |4*d^2*iteratedDerivWithin 3 M (Iio 0) V| ≤
      10*(2*N)^3*|u|^(-(1/2):ℝ)*|V|^(m-3) := by
  intro V M
  have hu := huv.trans_lt hv
  let b := v/2
  have hvb : v < b := by dsimp only [b]; linarith
  have hb : b < 0 := by dsimp only [b]; linarith
  let Q := fun w : ℝ => -|w|^(1/(2*m))
  have hMono : StrictMonoOn Q (Iio 0) := by
    intro x hx y hy hxy
    dsimp only [Q]
    rw [abs_of_neg (show x < 0 from hx), abs_of_neg (show y < 0 from hy)]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr (show y < 0 from hy).le)
      (neg_lt_neg hxy) (by positivity))
  let J := Icc (Q u) (Q b)
  have hQneg (w : ℝ) (hw : w < 0) : Q w < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hw.ne) _)
  have hJ : J ⊆ Iio 0 := fun _ hx => hx.2.trans_lt (hQneg b hb)
  have hV : V ∈ J := ⟨hMono.monotoneOn hu hv huv, (hMono hv hb hvb).le⟩
  have hSmooth : ContDiffOn ℝ (3 : ℕ) M (Iio 0) :=
    matchingModel_contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun w (hw : w ∈ Iio 0) => show (u,w) ∈ Iio 0 ×ˢ Iio 0 from ⟨hu,hw⟩)
  have hJet : iteratedDerivWithin 3 M J V = iteratedDerivWithin 3 M (Iio 0) V := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hJ (uniqueDiffOn_Icc (hMono hu hb (huv.trans_lt hvb)))
      isOpen_Iio.uniqueDiffOn hSmooth hV]
  have hφ := rr64A_curveGarfinkleJets (c := d) (m := m) hu hJ hV (by decide : 0 < 3)
  rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring] at hφ
  change iteratedDerivWithin 3 (fun W => GarfExact.phi d (u,outgoingPowerInverse m W)) J V =
    -2*d*iteratedDerivWithin 3 M J V at hφ
  have h := (rr64A_garfinkleChartScalarBounds hd hm hmN (huv.trans_lt hvb) hb V hV).2.2
  change |iteratedDerivWithin 3 (fun W => GarfExact.phi d (u,outgoingPowerInverse m W)) J V| ≤
    5*(2*N)^3*|u|^(-1/2:ℝ)*(-V)^(m-3) at h
  rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring] at h
  rw [← hJet, show 4*d^2*iteratedDerivWithin 3 M J V =
    -2*d*iteratedDerivWithin 3 (fun W => GarfExact.phi d (u,outgoingPowerInverse m W)) J V by
      rw [hφ]; ring, abs_mul, abs_mul (-2), abs_of_neg (show V < 0 from hQneg v hv)]
  have htwo : |(-2:ℝ)| * |d| ≤ 2 := by
    rw [abs_of_neg (by norm_num : (-2:ℝ) < 0)]
    linarith only [hd]
  exact (mul_le_mul htwo h (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- A matching point on a closed cut of the strip is approached by
matching points in the corresponding strict cut. For the left cut,
membership at the seam also guarantees a strict-left matching point. -/
theorem rrF1Ch_matchingTimeInClosure
    {uIn t σ Vend : ℝ} {T : Set (ℝ × ℝ)} {curve : ℝ → ℝ}
    (hT : T = {q : ℝ × ℝ | q.1 ∈ Icc uIn t ∧ curve q.1 ≤ q.2 ∧ q.2 ≤ Vend})
    (hCurve : StrictMonoOn curve (Icc uIn t)) (hIn : uIn ≤ t)
    (hEnd : curve t = Vend) (hσ : σ < Vend) (right : Bool) :
    let O := if right then Ioi σ else Iio σ
    let B := closure (T ∩ Prod.snd ⁻¹' O)
    let A := Icc uIn t ∩ curve ⁻¹' O
    let U := Icc uIn t ∩ (fun u => (u,curve u)) ⁻¹' B
    A ⊆ U ∧ U ⊆ closure A := by
  intro O B A U
  have hMem (u : ℝ) (hu : u ∈ Icc uIn t) : (u,curve u) ∈ T := by
    rw [hT]
    exact ⟨hu, le_rfl, hEnd ▸ hCurve.monotoneOn hu ⟨hIn,le_rfl⟩ hu.2⟩
  refine ⟨fun u hu => ⟨hu.1, subset_closure ⟨hMem u hu.1,hu.2⟩⟩,?_⟩
  intro u hu
  cases right
  · have hle : curve u ≤ σ :=
      (closure_minimal (fun _ h => (show _ < σ from h.2).le)
        (isClosed_Iic.preimage continuous_snd)) hu.2
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure (show u ∈ A from ⟨hu.1,hlt⟩)
    · have hNonempty : (T ∩ Prod.snd ⁻¹' Iio σ).Nonempty := by
        by_contra hEmpty
        have h := Set.not_nonempty_iff_eq_empty.mp hEmpty
        have hPoint : (u,curve u) ∈ closure (T ∩ Prod.snd ⁻¹' Iio σ) := hu.2
        rw [h, closure_empty] at hPoint
        exact hPoint
      obtain ⟨q,hqT,hqσ⟩ := hNonempty
      rw [hT] at hqT
      have hStrict : curve q.1 < curve u := heq ▸ hqT.2.1.trans_lt hqσ
      have hqu : q.1 < u := (hCurve.lt_iff_lt hqT.1 hu.1).mp hStrict
      have hA : Ico q.1 u ⊆ A := by
        intro w hw
        have hwI : w ∈ Icc uIn t := ⟨hqT.1.1.trans hw.1, hw.2.le.trans hu.1.2⟩
        refine ⟨hwI, ?_⟩
        change curve w < σ
        rw [← heq]
        exact hCurve hwI hu.1 hw.2
      exact closure_mono hA (by rw [closure_Ico hqu.ne]; exact ⟨hqu.le,le_rfl⟩)
  · have hle : σ ≤ curve u :=
      (closure_minimal (fun _ h => (show σ < _ from h.2).le)
        (isClosed_Ici.preimage continuous_snd)) hu.2
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure (show u ∈ A from ⟨hu.1,hlt⟩)
    · have hEnds : curve u < curve t := by rwa [← heq, hEnd]
      have hut : u < t := (hCurve.lt_iff_lt hu.1 ⟨hIn,le_rfl⟩).mp hEnds
      have hA : Ioc u t ⊆ A := by
        intro w hw
        have hwI : w ∈ Icc uIn t := ⟨hu.1.1.trans hw.1.le,hw.2⟩
        refine ⟨hwI, ?_⟩
        change σ < curve w
        rw [heq]
        exact hCurve hu.1 hwI hw.1
      exact closure_mono hA (by rw [closure_Ioc hut.ne]; exact ⟨le_rfl,hut.le⟩)

/-- On a strict side the open-strip and closed-side derivatives agree
through order three. The chart sends the strict outgoing cut to the
corresponding strict cut at the normalized seam. -/
theorem rrF1Ch_openSideJet
    {T : Set (ℝ × ℝ)} {J : Set ℝ} {χ : ℝ → ℝ} {σ : ℝ}
    {L : ℝ × ℝ → ℝ} (hClosed : IsClosed T)
    (hMono : StrictMonoOn χ J) (hσ : σ ∈ J)
    (hMap : MapsTo Prod.snd T J) (right : Bool) :
    let O := if right then Ioi σ else Iio σ
    let Topen := T ∩ Prod.snd ⁻¹' O
    let F := fun q : ℝ × ℝ => (q.1,χ q.2)
    let D := F '' closure Topen
    let E := F '' Topen
    UniqueDiffOn ℝ D → ContDiffOn ℝ (3 : ℕ) L D →
    ∀ j ≤ 3, EqOn ((partialV E)^[j] L) ((partialV D)^[j] L) E := by
  intro O Topen F D E hD hL j hj
  let V := if right then Ioi (χ σ) else Iio (χ σ)
  have hCl : closure Topen ⊆ T := closure_minimal inter_subset_left hClosed
  have hside (q : ℝ × ℝ) (h : q ∈ T) : q.2 ∈ O ↔ (F q).2 ∈ V := by
    cases right
    · exact (hMono.lt_iff_lt (hMap h) hσ).symm
    · exact (hMono.lt_iff_lt hσ (hMap h)).symm
  have hShape : E = D ∩ Prod.snd ⁻¹' V := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      exact ⟨⟨q,subset_closure hq,rfl⟩,(hside q hq.1).mp hq.2⟩
    · rintro _ ⟨⟨q,hq,rfl⟩,hqSide⟩
      exact ⟨q,⟨hCl hq,(hside q (hCl hq)).mpr hqSide⟩,rfl⟩
  have hO : IsOpen V := by
    cases right
    · exact isOpen_Iio
    · exact isOpen_Ioi
  have hE : UniqueDiffOn ℝ E := by
    rw [hShape]
    exact hD.inter (hO.preimage continuous_snd)
  exact Ren227.iterate_partialV_subset (image_mono subset_closure) hE hD hL hj

/-- In the negative power chart a strict cut is the strict cut at the
power label of the physical seam. -/
theorem rrF1Ch_strictPowerSide
    {b t : ℝ} {S : Set (ℝ × ℝ)} (hb : 0 < b) (ht : t < 0)
    (hS : ∀ q ∈ S, q.2 < 0) (right : Bool) :
    let P := fun p : ℝ × ℝ => (p.1, EpsChainB.negativePowerChart b p.2)
    let T := P '' S
    let σ := EpsChainB.negativePowerChart b t
    P '' (S ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t)) =
      T ∩ Prod.snd ⁻¹' (if right then Ioi σ else Iio σ) := by
  intro P T σ
  have hMono := (EpsChainB.negativePowerChart_diffeomorphism hb 1).strictMonoOn
  have hSide (p : ℝ × ℝ) (hp : p ∈ S) :
      p.2 ∈ (if right then Ioi t else Iio t) ↔
        (P p).2 ∈ (if right then Ioi σ else Iio σ) := by
    cases right
    · exact (hMono.lt_iff_lt (hS p hp) ht).symm
    · exact (hMono.lt_iff_lt ht (hS p hp)).symm
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp.1,rfl⟩,(hSide p hp.1).mp hp.2⟩
  · rintro _ ⟨⟨p,hp,rfl⟩,hq⟩
    exact ⟨p,⟨hp,(hSide p hp).mpr hq⟩,rfl⟩

end CriticalCollapse.Cond
