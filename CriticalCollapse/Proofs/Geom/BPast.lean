module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

namespace CriticalCollapse
namespace Geom

open Metric

/--: the backward order `q ≤_b p` iff `u_q ≥ u_p` and `ξ_q ≤ ξ_p`. -/
def bLe (q p : ℝ × ℝ) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2

/--: `J_b(p) := {q : q ≤_b p}`. -/
def bCone (p : ℝ × ℝ) : Set (ℝ × ℝ) := {q | bLe q p}

/--: `S ⊂ K` is b-past in `K` if `p ∈ S`, `q ∈ K`, `q ≤_b p` imply `q ∈ S`. -/
def IsBPast (K S : Set (ℝ × ℝ)) : Prop :=
  S ⊆ K ∧ ∀ p ∈ S, ∀ q ∈ K, bLe q p → q ∈ S

/--: type R domain `K_R = [u₁, u₂] × [ξ₁, ξ₂]`. -/
def kR (u₁ u₂ ξ₁ ξ₂ : ℝ) : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc ξ₁ ξ₂

/--: type R time function `τ(q) := (u₂ - u_q) + (ξ_q - ξ₁)`. -/
def tauR (u₂ ξ₁ : ℝ) (q : ℝ × ℝ) : ℝ := (u₂ - q.1) + (q.2 - ξ₁)

/--: type R data set `𝔇_R = L ∪ B`, `L = {u₂} × [ξ₁, ξ₂]`,
`B = [u₁, u₂] × {ξ₁}`. -/
def dataR (u₁ u₂ ξ₁ ξ₂ : ℝ) : Set (ℝ × ℝ) :=
  ({u₂} ×ˢ Set.Icc ξ₁ ξ₂) ∪ (Set.Icc u₁ u₂ ×ˢ {ξ₁})

/--: type M domain `K_M = {u₁ ≤ u ≤ u_*, u ≤ ξ ≤ X₂}`. -/
def kM (u₁ uS X₂ : ℝ) : Set (ℝ × ℝ) := {q | u₁ ≤ q.1 ∧ q.1 ≤ uS ∧ q.1 ≤ q.2 ∧ q.2 ≤ X₂}

/--: type M time function `τ(q) := ξ_q - u_q`. -/
def tauM (q : ℝ × ℝ) : ℝ := q.2 - q.1

/--: type M data set `𝔇_M = Γ_K ∪ C_*`, `Γ_K = {(u,u) : u₁ ≤ u ≤ u_*}`,
`C_* = {u_*} × [u_*, X₂]`. -/
def dataM (u₁ uS X₂ : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 = q.2 ∧ u₁ ≤ q.1 ∧ q.1 ≤ uS} ∪ ({uS} ×ˢ Set.Icc uS X₂)

theorem isClosed_bCone (p : ℝ × ℝ) : IsClosed (bCone p) :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd continuous_const)

theorem isClosed_kM (u₁ uS X₂ : ℝ) : IsClosed (kM u₁ uS X₂) := by
  have h : kM u₁ uS X₂ = {q : ℝ × ℝ | u₁ ≤ q.1} ∩ ({q | q.1 ≤ uS} ∩
      ({q | q.1 ≤ q.2} ∩ {q | q.2 ≤ X₂})) := by
    ext q; simp only [kM, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))

theorem isCompact_kR (u₁ u₂ ξ₁ ξ₂ : ℝ) : IsCompact (kR u₁ u₂ ξ₁ ξ₂) :=
  isCompact_Icc.prod isCompact_Icc

theorem isCompact_kM (u₁ uS X₂ : ℝ) : IsCompact (kM u₁ uS X₂) :=
  ((isCompact_Icc (a := u₁) (b := uS)).prod (isCompact_Icc (a := u₁) (b := X₂))).of_isClosed_subset
    (isClosed_kM u₁ uS X₂) (fun q ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨by linarith, h4⟩⟩)

/-- Closure transfer: if a continuous `g` maps `S` into `S` and `g p = q`, then
`p ∈ closure S → q ∈ closure S`. -/
theorem mem_closure_of_retract {S : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} (hg : Continuous g)
    (hS : Set.MapsTo g S S) {p q : ℝ × ℝ} (hp : p ∈ closure S) (hq : g p = q) :
    q ∈ closure S := hq ▸ map_mem_closure hg hp hS

/-- A point is in the closure of `s` if all small `+u` shifts lie in `s`. -/
theorem mem_closure_of_shift_u {s : Set (ℝ × ℝ)} {q : ℝ × ℝ} {H : ℝ} (hH : 0 < H)
    (h : ∀ η, 0 < η → η ≤ H → ((q.1 + η, q.2) : ℝ × ℝ) ∈ s) : q ∈ closure s := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(q.1 + min (ε / 2) H, q.2), h _ (lt_min (by linarith) hH) (min_le_right _ _), ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
    show q.1 - (q.1 + min (ε / 2) H) = -min (ε / 2) H by ring, abs_neg,
    abs_of_pos (lt_min (by linarith) hH)]
  exact max_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hε

/-- A point is in the closure of `s` if all small `-ξ` shifts lie in `s`. -/
theorem mem_closure_of_shift_v {s : Set (ℝ × ℝ)} {q : ℝ × ℝ} {H : ℝ} (hH : 0 < H)
    (h : ∀ η, 0 < η → η ≤ H → ((q.1, q.2 - η) : ℝ × ℝ) ∈ s) : q ∈ closure s := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(q.1, q.2 - min (ε / 2) H), h _ (lt_min (by linarith) hH) (min_le_right _ _), ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
    show q.2 - (q.2 - min (ε / 2) H) = min (ε / 2) H by ring,
    abs_of_pos (lt_min (by linarith) hH)]
  exact max_lt hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))

/-- Convex combinations preserve a non-strict linear inequality. -/
theorem convComb_le {a b x₁ x₂ y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) : a * x₁ + b * y₁ ≤ a * x₂ + b * y₂ := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Generic sublevel-set fact (iv) from monotonicity of `τ` and approximation from below. -/
theorem sublevel_of_approx {K P : Set (ℝ × ℝ)} {τ : ℝ × ℝ → ℝ} (hτc : Continuous τ)
    (hτ0 : ∀ q ∈ K, 0 ≤ τ q) (hτm : ∀ p q, bLe q p → τ q ≤ τ p)
    (happrox : ∀ q ∈ P, 0 < τ q → q ∈ closure {x | x ∈ bCone q ∩ P ∧ τ x < τ q})
    (hP : IsBPast K P) (hPc : IsCompact P) (t : ℝ) :
    IsBPast K (P ∩ {q | τ q ≤ t}) ∧ IsCompact (P ∩ {q | τ q ≤ t}) ∧
    (0 ≤ t → P ∩ {q | τ q ≤ t} = closure (P ∩ {q | τ q < t}) ∪ (P ∩ {q | τ q = 0})) := by
  refine ⟨⟨fun q hq => hP.1 hq.1, fun p hp q hqK hqp =>
      ⟨hP.2 p hp.1 q hqK hqp, le_trans (hτm p q hqp) hp.2⟩⟩,
    hPc.inter_right (isClosed_le hτc continuous_const), fun ht => ?_⟩
  have hPcl : IsClosed P := hPc.isClosed
  ext q
  constructor
  · rintro ⟨hqP, hqt⟩
    have hqt : τ q ≤ t := hqt
    rcases eq_or_lt_of_le (hτ0 q (hP.1 hqP)) with h0 | hpos
    · exact Or.inr ⟨hqP, h0.symm⟩
    rcases lt_or_eq_of_le hqt with hlt | heq
    · exact Or.inl (subset_closure ⟨hqP, hlt⟩)
    · left
      refine closure_mono ?_ (happrox q hqP hpos)
      rintro x ⟨⟨-, hxP⟩, hx⟩
      exact ⟨hxP, heq ▸ hx⟩
  · rintro (h | ⟨hqP, h0⟩)
    · have hsub : closure (P ∩ {q | τ q < t}) ⊆ P ∩ {q | τ q ≤ t} :=
        closure_minimal (fun x hx => ⟨hx.1, show τ x ≤ t from le_of_lt hx.2⟩)
          (hPcl.inter (isClosed_le hτc continuous_const))
      exact hsub h
    · have h0' : τ q = 0 := h0
      exact ⟨hqP, show τ q ≤ t by linarith⟩

/-! ### Type R -/

theorem tauR_mono (u₂ ξ₁ : ℝ) (p q : ℝ × ℝ) (h : bLe q p) : tauR u₂ ξ₁ q ≤ tauR u₂ ξ₁ p := by
  unfold tauR; obtain ⟨h1, h2⟩ := h; linarith

theorem bPast_closure_R {u₁ u₂ ξ₁ ξ₂ : ℝ} {S : Set (ℝ × ℝ)} (hS : IsBPast (kR u₁ u₂ ξ₁ ξ₂) S) :
    IsBPast (kR u₁ u₂ ξ₁ ξ₂) (closure S ∩ kR u₁ u₂ ξ₁ ξ₂) := by
  refine ⟨fun x hx => hx.2, fun p hp q hqK hqp => ⟨?_, hqK⟩⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun x => (max q.1 x.1, min q.2 x.2)
  have hg : Continuous g :=
    (continuous_const.max continuous_fst).prodMk (continuous_const.min continuous_snd)
  refine mem_closure_of_retract hg (fun x hx => ?_) hp.1 ?_
  · obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hqK
    obtain ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩ := hS.1 hx
    refine hS.2 x hx _ ⟨⟨le_max_of_le_left hq1, max_le hq2 hx2⟩,
      ⟨le_min hq3 hx3, min_le_of_left_le hq4⟩⟩ ⟨le_max_right _ _, min_le_right _ _⟩
  · exact Prod.ext (max_eq_left hqp.1) (min_eq_left hqp.2)

/-- Graph node GT-CONT-BP, type R: on `K_R = [u₁,u₂] × [ξ₁,ξ₂]`
with `τ = (u₂ - u) + (ξ - ξ₁)` and data set `𝔇_R = L ∪ B`:
(i) the closure in `K_R` of a b-past set is b-past;
(ii) `J_b(p) ∩ K_R` is compact and convex, and lies in every b-past `S ∋ p`;
(iii) every `q` in a b-past `P` with `τ(q) > 0` is a limit of points of `J_b(q) ∩ P` with
smaller `τ`;
(iv) for compact b-past `P`, `P ∩ {τ ≤ t}` is b-past and compact, and for `t ≥ 0` it equals
`cl(P ∩ {τ < t}) ∪ (P ∩ {τ = 0})`;
(v) for b-past `S`, b-past `Z ⊆ S` with `𝔇_R ∩ S ⊆ Z`, and `q ∈ S`: the `+u` ray
`[u_q, u₂] × {ξ_q}` lies in `S`, its endpoint lies in `𝔇_R ∩ Z`, and `{u : (u, ξ_q) ∈ Z}` is an
up-set of the ray; likewise the `-ξ` ray `{u_q} × [ξ₁, ξ_q]` lies in `S`, its endpoint lies in
`𝔇_R ∩ Z`, and its intersection with `Z` is a down-set of the ray. -/
theorem gtContBp_typeR (u₁ u₂ ξ₁ ξ₂ : ℝ) :
    (∀ S, IsBPast (kR u₁ u₂ ξ₁ ξ₂) S →
      IsBPast (kR u₁ u₂ ξ₁ ξ₂) (closure S ∩ kR u₁ u₂ ξ₁ ξ₂)) ∧
    (∀ p ∈ kR u₁ u₂ ξ₁ ξ₂, IsCompact (bCone p ∩ kR u₁ u₂ ξ₁ ξ₂) ∧
      Convex ℝ (bCone p ∩ kR u₁ u₂ ξ₁ ξ₂)) ∧
    (∀ S, IsBPast (kR u₁ u₂ ξ₁ ξ₂) S → ∀ p ∈ S, bCone p ∩ kR u₁ u₂ ξ₁ ξ₂ ⊆ S) ∧
    (∀ P, IsBPast (kR u₁ u₂ ξ₁ ξ₂) P → ∀ q ∈ P, 0 < tauR u₂ ξ₁ q →
      q ∈ closure {x | x ∈ bCone q ∩ P ∧ tauR u₂ ξ₁ x < tauR u₂ ξ₁ q}) ∧
    (∀ P, IsBPast (kR u₁ u₂ ξ₁ ξ₂) P → IsCompact P → ∀ t : ℝ,
      IsBPast (kR u₁ u₂ ξ₁ ξ₂) (P ∩ {q | tauR u₂ ξ₁ q ≤ t}) ∧
      IsCompact (P ∩ {q | tauR u₂ ξ₁ q ≤ t}) ∧
      (0 ≤ t → P ∩ {q | tauR u₂ ξ₁ q ≤ t} =
        closure (P ∩ {q | tauR u₂ ξ₁ q < t}) ∪ (P ∩ {q | tauR u₂ ξ₁ q = 0}))) ∧
    (∀ S Z, IsBPast (kR u₁ u₂ ξ₁ ξ₂) S → IsBPast (kR u₁ u₂ ξ₁ ξ₂) Z → Z ⊆ S →
      dataR u₁ u₂ ξ₁ ξ₂ ∩ S ⊆ Z → ∀ q ∈ S,
        (∀ u, q.1 ≤ u → u ≤ u₂ → ((u, q.2) : ℝ × ℝ) ∈ S) ∧
        ((u₂, q.2) : ℝ × ℝ) ∈ dataR u₁ u₂ ξ₁ ξ₂ ∩ Z ∧
        (∀ u u', ((u, q.2) : ℝ × ℝ) ∈ Z → u ≤ u' → u' ≤ u₂ → ((u', q.2) : ℝ × ℝ) ∈ Z) ∧
        (∀ ξ, ξ₁ ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S) ∧
        ((q.1, ξ₁) : ℝ × ℝ) ∈ dataR u₁ u₂ ξ₁ ξ₂ ∩ Z ∧
        (∀ ξ ξ', ((q.1, ξ) : ℝ × ℝ) ∈ Z → ξ₁ ≤ ξ' → ξ' ≤ ξ → ((q.1, ξ') : ℝ × ℝ) ∈ Z)) := by
  have happrox : ∀ P, IsBPast (kR u₁ u₂ ξ₁ ξ₂) P → ∀ q ∈ P, 0 < tauR u₂ ξ₁ q →
      q ∈ closure {x | x ∈ bCone q ∩ P ∧ tauR u₂ ξ₁ x < tauR u₂ ξ₁ q} := by
    intro P hP q hq hτ
    obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hP.1 hq
    rcases lt_or_eq_of_le hq2 with hlt | heq
    · refine mem_closure_of_shift_u (H := u₂ - q.1) (by linarith) (fun η hη hηH => ?_)
      have hb : bLe ((q.1 + η, q.2) : ℝ × ℝ) q := ⟨by simp only; linarith, le_rfl⟩
      refine ⟨⟨hb, hP.2 q hq _ ⟨⟨by simp only; linarith, by simp only; linarith⟩,
        ⟨hq3, hq4⟩⟩ hb⟩, ?_⟩
      unfold tauR; simp only; linarith
    · have hpos : 0 < q.2 - ξ₁ := by unfold tauR at hτ; rw [heq] at hτ; linarith
      refine mem_closure_of_shift_v (H := q.2 - ξ₁) hpos (fun η hη hηH => ?_)
      have hb : bLe ((q.1, q.2 - η) : ℝ × ℝ) q := ⟨le_rfl, by simp only; linarith⟩
      refine ⟨⟨hb, hP.2 q hq _ ⟨⟨hq1, hq2⟩, ⟨by simp only; linarith,
        by simp only; linarith⟩⟩ hb⟩, ?_⟩
      unfold tauR; simp only; linarith
  refine ⟨fun S hS => bPast_closure_R hS, fun p _ => ⟨?_, ?_⟩,
    fun S hS p hp x hx => hS.2 p hp x hx.2 hx.1, happrox, fun P hP hPc t => ?_,
    fun S Z hS hZ hZS hDZ q hq => ?_⟩
  · rw [Set.inter_comm]; exact (isCompact_kR _ _ _ _).inter_right (isClosed_bCone p)
  · intro x hx y hy a b ha hb hab
    obtain ⟨⟨hx1, hx2⟩, ⟨⟨hx3, hx4⟩, ⟨hx5, hx6⟩⟩⟩ := hx
    obtain ⟨⟨hy1, hy2⟩, ⟨⟨hy3, hy4⟩, ⟨hy5, hy6⟩⟩⟩ := hy
    have e : ∀ c : ℝ, c = a * c + b * c := fun c => by rw [← add_mul, hab, one_mul]
    simp only [bCone, bLe, kR, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [e p.1]; exact convComb_le ha hb hx1 hy1
    · rw [e p.2]; exact convComb_le ha hb hx2 hy2
    · rw [e u₁]; exact convComb_le ha hb hx3 hy3
    · rw [e u₂]; exact convComb_le ha hb hx4 hy4
    · rw [e ξ₁]; exact convComb_le ha hb hx5 hy5
    · rw [e ξ₂]; exact convComb_le ha hb hx6 hy6
  · have hc : Continuous (tauR u₂ ξ₁) := by
      show Continuous (fun q : ℝ × ℝ => (u₂ - q.1) + (q.2 - ξ₁))
      fun_prop
    exact sublevel_of_approx (K := kR u₁ u₂ ξ₁ ξ₂) (τ := tauR u₂ ξ₁) hc
      (fun q ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ => by unfold tauR; linarith) (tauR_mono u₂ ξ₁)
      (happrox P hP) hP hPc t
  · obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hS.1 hq
    have rayU : ∀ u, q.1 ≤ u → u ≤ u₂ → ((u, q.2) : ℝ × ℝ) ∈ S := fun u h1 h2 =>
      hS.2 q hq _ ⟨⟨by linarith, h2⟩, ⟨hq3, hq4⟩⟩ ⟨h1, le_rfl⟩
    have rayV : ∀ ξ, ξ₁ ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S := fun ξ h1 h2 =>
      hS.2 q hq _ ⟨⟨hq1, hq2⟩, ⟨h1, by linarith⟩⟩ ⟨le_rfl, h2⟩
    have dU : ((u₂, q.2) : ℝ × ℝ) ∈ dataR u₁ u₂ ξ₁ ξ₂ :=
      Or.inl ⟨rfl, ⟨hq3, hq4⟩⟩
    have dV : ((q.1, ξ₁) : ℝ × ℝ) ∈ dataR u₁ u₂ ξ₁ ξ₂ :=
      Or.inr ⟨⟨hq1, hq2⟩, rfl⟩
    refine ⟨rayU, ⟨dU, hDZ ⟨dU, rayU u₂ hq2 le_rfl⟩⟩, fun u u' hu h1 h2 => ?_, rayV,
      ⟨dV, hDZ ⟨dV, rayV ξ₁ le_rfl hq3⟩⟩, fun ξ ξ' hξ h1 h2 => ?_⟩
    · obtain ⟨⟨hu1, -⟩, -⟩ := hZ.1 hu
      exact hZ.2 _ hu _ ⟨⟨by linarith, h2⟩, ⟨hq3, hq4⟩⟩ ⟨h1, le_rfl⟩
    · obtain ⟨-, ⟨-, hξ2⟩⟩ := hZ.1 hξ
      exact hZ.2 _ hξ _ ⟨⟨hq1, hq2⟩, ⟨h1, by linarith⟩⟩ ⟨le_rfl, h2⟩

end Geom
end CriticalCollapse
