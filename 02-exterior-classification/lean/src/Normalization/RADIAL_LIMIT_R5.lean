import TOD2_NORM_RADIAL_KILLING_BOUND_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! C30R L369–389: the exact two-ended finite absorption
produces a genuine quantitative limit at infinity. If this
limit vanishes, take the far endpoint in the same finite-window
estimate before allowing it to tend to infinity. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3900000

theorem norm_killing_radial_power_limit {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : ℝ→F) (R α A : ℝ) (ha : 0<α)
    (vary : ∀ r u : ℝ, R ≤ r → r ≤ u → ‖L r-L u‖≤A*r^(-α)) :
    ∃ limL : F,Tendsto L atTop (𝓝 limL) ∧ ∀ r : ℝ, R ≤ r → ‖L r-limL‖≤A*r^(-α) := by
  have t₀ : Tendsto (fun r:ℝ=>A*r^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (_root_.tendsto_rpow_neg_atTop ha)
  have C : Cauchy (Filter.map L atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    have Q : ∀ᶠ r:ℝ in atTop,A*r^(-α)<ε := t₀.eventually (Iio_mem_nhds hε)
    obtain ⟨r,hr⟩ := eventually_atTop.mp Q
    let z := max R r
    let U := Set.range (fun x:{t:ℝ//z≤t}=>L x.val)
    refine ⟨U,?_,?_⟩
    · change ∀ᶠ x:ℝ in atTop,L x∈U
      filter_upwards [eventually_ge_atTop z] with x hx
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro v ⟨x,rfl⟩ w ⟨y,rfl⟩
      rcases le_total x.val y.val with h|h
      · rw [dist_eq_norm]
        exact (vary x.val y.val ((le_max_left _ _).trans x.property) h).trans_lt
          (hr x.val ((le_max_right _ _).trans x.property))
      · rw [dist_comm,dist_eq_norm]
        exact (vary y.val x.val ((le_max_left _ _).trans y.property) h).trans_lt
          (hr y.val ((le_max_right _ _).trans y.property))
  obtain ⟨l,hl⟩ := cauchy_map_iff_exists_tendsto.mp C
  refine ⟨l,hl,fun r h=>?_⟩
  have Y : Tendsto (fun u=>‖L r-L u‖) atTop (𝓝 ‖L r-l‖) :=
    (tendsto_const_nhds.sub hl).norm
  exact le_of_tendsto Y ((eventually_ge_atTop r).mono (fun u hu=>vary r u h hu))

theorem norm_killing_transport_no_rotation_tail
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : ℝ→E) (L dL : ℝ→F) (α R C : ℝ)
    (hR : 0<R) (hα : 0<α) (hC : 0≤C)
    (hd : ∀ u : ℝ, R ≤ u → HasDerivAt L (dL u) u)
    (cd : ContinuousOn dL (Ici R))
    (price : ∀ r : ℝ, R ≤ r → ‖dL r‖≤C*r^(-2-α:ℝ)*‖T r‖+C*r^(-1-α:ℝ)*‖L r‖)
    (absorb : ∀ r u : ℝ, R ≤ r → r ≤ u → ∀ b ∈ Icc r u, ∀ v ∈ Icc r u,
      ‖T v‖/v+‖L v‖≤2*(‖T r‖/r+(1+C)*‖L b‖)) :
    ∃ limL : F,Tendsto L atTop (𝓝 limL) ∧
      (limL = 0 → ∀ r : ℝ, R ≤ r → ‖L r‖≤(2*C/α)*r^(-1-α:ℝ)*‖T r‖) := by
  have U := fun r (hr:R≤r)=>hR.trans_le hr
  have vary (r u : ℝ) (hr : R≤r) (hru : r≤u) (b : ℝ) (hb : b∈Icc r u) :
      ‖L r-L u‖≤C*(2*(‖T r‖/r+(1+C)*‖L b‖))*(r^(-α)/α) := by
    let M := 2*(‖T r‖/r+(1+C)*‖L b‖)
    have M0 : 0≤M := by
      dsimp [M]
      exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg (norm_nonneg _) (U r hr).le)
        (mul_nonneg (by linarith only [hC]) (norm_nonneg _)))
    have inc : Icc r u⊆Ici R := fun _ h=>hr.trans h.1
    have cL : ContinuousOn L (Icc r u) := fun v hv=>(hd v (inc hv)).continuousAt.continuousWithinAt
    have calcD (v : ℝ) (hv : v∈Icc r u) : ‖dL v‖≤C*M*v^(-1-α:ℝ) := by
      have pos := U v (inc hv)
      have rw0 : v^(-2-α:ℝ)=v^(-1-α:ℝ)/v := by
        rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add pos]; congr 1; ring
      calc
        _ ≤ C*v^(-2-α:ℝ)*‖T v‖+C*v^(-1-α:ℝ)*‖L v‖ := price v (inc hv)
        _ = (C*v^(-1-α:ℝ))*(‖T v‖/v+‖L v‖) := by rw [rw0]; ring
        _ ≤ (C*v^(-1-α:ℝ))*M :=
          mul_le_mul_of_nonneg_left (absorb r u hr hru b hb v hv) (mul_nonneg hC (Real.rpow_nonneg pos.le _))
        _ = _ := by ring
    exact original_killing_radial_skew_variation L dL α r u C M hα (U r hr) hC M0
      cL (cd.mono inc) (fun v hv=>hd v (hr.trans hv.1.le)) calcD r ⟨le_rfl,hru⟩ u ⟨hru,le_rfl⟩
  let B := 2*(‖T R‖/R+(1+C)*‖L R‖)
  have base (v : ℝ) (hv : R≤v) : ‖T v‖/v+‖L v‖≤B :=
    absorb R v le_rfl hv R ⟨le_rfl,hv⟩ v ⟨hv,le_rfl⟩
  have A (r u : ℝ) (hr : R≤r) (hu : r≤u) : ‖L r-L u‖≤((2*(2+C)*C*B)/α)*r^(-α) := by
    have h := vary r u hr hu r ⟨le_rfl,hu⟩
    have b₀ := base r hr
    have t : ‖T r‖/r≤B := by linarith only [b₀,norm_nonneg (L r)]
    have k : ‖L r‖≤B := by linarith only [b₀,div_nonneg (norm_nonneg (T r)) (U r hr).le]
    have P := add_le_add t (mul_le_mul_of_nonneg_left k (by linarith only [hC] : 0≤1+C))
    have pos : 0≤2*C*(r^(-α)/α) :=
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hC) (div_nonneg (Real.rpow_nonneg (U r hr).le _) hα.le)
    have Q := mul_le_mul_of_nonneg_right P pos
    calc
      _ ≤ _ := h
      _ = (‖T r‖/r+(1+C)*‖L r‖)*(2*C*(r^(-α)/α)) := by ring
      _ ≤ _ := Q
      _ = ((2*(2+C)*C*B)/α)*r^(-α) := by ring
  obtain ⟨l,hl,-⟩ := norm_killing_radial_power_limit L R α ((2*(2+C)*C*B)/α) hα A
  refine ⟨l,hl,fun nz r hr=>?_⟩
  have Bup : Tendsto (fun u=>C*(2*(‖T r‖/r+(1+C)*‖L u‖))*(r^(-α)/α))
      atTop (𝓝 (C*(2*(‖T r‖/r))*(r^(-α)/α))) := by
    have e : Tendsto (fun u=>‖L u‖) atTop (𝓝 0) := by rw [nz] at hl; simpa only [norm_zero] using hl.norm
    have h₀ : Tendsto (fun _ : ℝ=>‖T r‖/r) atTop (𝓝 (‖T r‖/r)) := tendsto_const_nhds
    have h₁ : Tendsto (fun _ : ℝ=>1+C) atTop (𝓝 (1+C)) := tendsto_const_nhds
    have q := ((h₀.add (h₁.mul e)).const_mul (2:ℝ)).const_mul C
    simpa only [mul_zero,add_zero] using q.mul_const (r^(-α)/α)
  have area : Tendsto (fun u=>‖L r-L u‖) atTop (𝓝 ‖L r‖) := by rw [nz] at hl; simpa only [sub_zero] using (tendsto_const_nhds.sub hl).norm
  have q := le_of_tendsto_of_tendsto area Bup
    ((eventually_ge_atTop r).mono (fun u hu=>vary r u hr hu u ⟨hu,le_rfl⟩))
  have eq : r^(-1-α:ℝ)=r^(-α)/r := by
    rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add (U r hr)]; congr 1; ring
  rw [eq]
  exact q.trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_killing_radial_power_limit
#print axioms EMClassification.norm_killing_transport_no_rotation_tail
