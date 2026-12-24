import integration_tod3.SpinActualLocalRepresentativeGlue
import integration_tod3.SpinActualChartL2Union

/-! When the original compact or growing tests are written in a
finite set of genuine overlapping spin frames, their local strong
limits are not unrelated functions. The same unitary transitions
carry the limits, and the true scalar norm converges on the whole
finite core used by the C30R rigidity argument. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 850000 in
theorem actual_unitary_chart_limits_agree_on_overlap
    {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    (U V : Set X) (Uo : IsOpen U) (Vo : IsOpen V)
    (A : X→E→ₗᵢ[ℝ] E) (q p : ℕ→X→E) (u v : X→E)
    (co : ∀ n x,x∈U∩V→q n x=A x (p n x))
    (uC : ContinuousOn u U) (vC : ContinuousOn (fun x=>A x (v x)) (U∩V))
    (qu : ∀ n,IntegrableOn (fun x=>‖q n x-u x‖^2) U μ)
    (pv : ∀ n,IntegrableOn (fun x=>‖p n x-v x‖^2) V μ)
    (ul : Tendsto (fun n=>∫ x in U,‖q n x-u x‖^2 ∂μ) atTop (𝓝 0))
    (vl : Tendsto (fun n=>∫ x in V,‖p n x-v x‖^2 ∂μ) atTop (𝓝 0)) :
    EqOn u (fun x=>A x (v x)) (U∩V) := by
  let W := U∩V
  let f := fun x=>‖u x-A x (v x)‖^2
  let e := fun (n : ℕ) x=>‖q n x-u x‖^2
  let e' := fun (n : ℕ) x=>‖p n x-v x‖^2
  have Wo : IsOpen W := Uo.inter Vo
  have uW : ContinuousOn u W := uC.mono inter_subset_left
  have fm : AEStronglyMeasurable f (μ.restrict W) :=
    ((uW.sub vC).norm.pow 2).aestronglyMeasurable Wo.measurableSet
  have point (n : ℕ) (x : X) (hx : x∈W) : f x≤2*e n x+2*e' n x := by
    have id : u x-A x (v x)=(u x-q n x)+A x (p n x-v x) := by
      rw [map_sub,←co n x hx]
      abel
    have P : ‖u x-A x (v x)‖≤‖q n x-u x‖+‖p n x-v x‖ := by
      rw [id]
      calc
        _≤‖u x-q n x‖+‖A x (p n x-v x)‖ := norm_add_le ..
        _=_ := by rw [norm_sub_rev,(A x).norm_map]
    have S := pow_le_pow_left₀ (norm_nonneg (u x-A x (v x))) P 2
    change ‖u x-A x (v x)‖^2≤_
    dsimp [e,e']
    nlinarith only [S,sq_nonneg (‖q n x-u x‖-‖p n x-v x‖)]
  have iW (n : ℕ) : Integrable (fun x=>2*e n x+2*e' n x) (μ.restrict W) :=
    (((qu n).mono_set inter_subset_left).const_mul 2).add
      (((pv n).mono_set inter_subset_right).const_mul 2)
  have fI : Integrable f (μ.restrict W) :=
    (iW 0).mono' fm (by
      filter_upwards [ae_restrict_mem (μ:=μ) Wo.measurableSet] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact point 0 x hx)
  have intPrice (n : ℕ) :
      (∫ x in W,f x ∂μ)≤2*(∫ x in U,e n x ∂μ)+2*(∫ x in V,e' n x ∂μ) := by
    have B : ∀ᵐ x ∂μ.restrict W,f x≤2*e n x+2*e' n x :=
      (ae_restrict_mem (μ:=μ) Wo.measurableSet).mono (point n)
    refine (integral_mono_ae fI (iW n) B).trans ?_
    rw [integral_add (((qu n).mono_set inter_subset_left).const_mul 2)
      (((pv n).mono_set inter_subset_right).const_mul 2),integral_const_mul,integral_const_mul]
    have i1 := setIntegral_mono_set (qu n) (ae_of_all (μ.restrict U) (fun x=>sq_nonneg ‖q n x-u x‖))
      (ae_of_all μ (fun (x : X) (hx : x∈W)=>hx.1))
    have i2 := setIntegral_mono_set (pv n) (ae_of_all (μ.restrict V) (fun x=>sq_nonneg ‖p n x-v x‖))
      (ae_of_all μ (fun (x : X) (hx : x∈W)=>hx.2))
    linarith only [i1,i2]
  have b0 : (∫ x in W,f x ∂μ)≤0 := by
    apply ge_of_tendsto (show Tendsto
      (fun n=>2*(∫ x in U,e n x ∂μ)+2*(∫ x in V,e' n x ∂μ)) atTop (𝓝 0) by
      simpa only [mul_zero,add_zero] using (ul.const_mul 2).add (vl.const_mul 2))
    exact Eventually.of_forall intPrice
  have fn : ∀ᵐ x ∂μ.restrict W,0≤f x := ae_of_all _ (fun _=>sq_nonneg _)
  have z : f=ᵐ[μ.restrict W] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae fn fI).mp (le_antisymm b0 (integral_nonneg_of_ae fn))
  have P : u=ᵐ[μ.restrict W] fun x=>A x (v x) := z.mono (fun x h=>by
    change ‖u x-A x (v x)‖^2=0 at h
    have e : ‖u x-A x (v x)‖*‖u x-A x (v x)‖=0 := by simpa only [pow_two] using h
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp e).elim id id)))
  exact Measure.eqOn_of_ae_eq P uW vC (by rw [Wo.interior_eq]; exact subset_closure)

set_option maxHeartbeats 850000 in
theorem actual_common_spin_amplitude_strong_on_full_core
    {X I E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    (U : I→Set X) (Uo : ∀ i,IsOpen (U i)) (cover : ∀ x,∃ i,x∈U i)
    (A : I→I→X→E→ₗᵢ[ℝ] E) (u : ℕ→I→X→E) (q : I→X→E)
    (a : ℕ→X→ℝ) (aC : ∀ n,Continuous (a n))
    (aR : ∀ n i x,x∈U i→a n x=‖u n i x‖)
    (tr : ∀ n i j x,x∈U i∩U j→u n i x=A i j x (u n j x))
    (qC : ∀ i,ContinuousOn (q i) (U i))
    (tC : ∀ i j,ContinuousOn (fun x=>A i j x (q j x)) (U i∩U j))
    (iq : ∀ n i,IntegrableOn (fun x=>‖u n i x-q i x‖^2) (U i) μ)
    (ql : ∀ i,Tendsto (fun n=>∫ x in U i,‖u n i x-q i x‖^2 ∂μ) atTop (𝓝 0)) :
    ∃ Q : X→ℝ,Continuous Q ∧
      (∀ i x,x∈U i→Q x=‖q i x‖) ∧
      (∀ i j,EqOn (q i) (fun x=>A i j x (q j x)) (U i∩U j)) ∧
      (∀ n,Integrable (fun x=>(a n x-Q x)^2) μ) ∧
      Tendsto (fun n=>∫ x,(a n x-Q x)^2 ∂μ) atTop (𝓝 0) := by
  classical
  have agree (i j : I) : EqOn (q i) (fun x=>A i j x (q j x)) (U i∩U j) :=
    actual_unitary_chart_limits_agree_on_overlap (U i) (U j) (Uo i) (Uo j)
      (A i j) (fun n=>u n i) (fun n=>u n j) (q i) (q j) (fun n=>tr n i j)
      (qC i) (tC i j) (fun n=>iq n i) (fun n=>iq n j) (ql i) (ql j)
  choose k kx using cover
  let Q := fun x=>‖q (k x) x‖
  have read (i : I) (x : X) (hx : x∈U i) : Q x=‖q i x‖ := by
    unfold Q
    rw [agree i (k x) ⟨hx,kx x⟩,(A i (k x) x).norm_map]
  have Qc : Continuous Q := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have N : ∀ᶠ y in 𝓝 x,y∈U (k x) := (Uo (k x)).mem_nhds (kx x)
    have E : Q=ᶠ[𝓝 x] (fun y=>‖q (k x) y‖) := N.mono (fun y hy=>read (k x) y hy)
    exact (((qC (k x)).norm x (kx x)).continuousAt ((Uo (k x)).mem_nhds (kx x))).congr E.symm
  let e := fun (n : ℕ) x=>(a n x-Q x)^2
  have em (n : ℕ) : AEStronglyMeasurable (e n) μ := (((aC n).sub Qc).pow 2).aestronglyMeasurable
  have comp (n : ℕ) (i : I) (x : X) (hx : x∈U i) : e n x≤‖u n i x-q i x‖^2 := by
    unfold e
    rw [aR n i x hx,read i x hx,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _
  have EI (n : ℕ) (i : I) : IntegrableOn (e n) (U i) μ :=
    (iq n i).mono' ((em n).mono_measure Measure.restrict_le_self)
      ((ae_restrict_mem (μ:=μ) (Uo i).measurableSet).mono (fun x hx=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact comp n i x hx))
  have EL (i : I) : Tendsto (fun n=>∫ x in U i,e n x ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ql i)
      (Eventually.of_forall fun n=>integral_nonneg (fun _=>sq_nonneg _)) ?_
    exact Eventually.of_forall (fun n=>integral_mono_ae (EI n i) (iq n i)
      ((ae_restrict_mem (μ:=μ) (Uo i).measurableSet).mono (comp n i)))
  obtain ⟨I,L⟩ := actual_finite_full_chart_L2_union U (fun i=>(Uo i).measurableSet) (fun x=>⟨k x,kx x⟩) e em
    (fun _ _=>sq_nonneg _) EI EL
  exact ⟨Q,Qc,read,agree,I,L⟩

#print axioms actual_unitary_chart_limits_agree_on_overlap
#print axioms actual_common_spin_amplitude_strong_on_full_core
end
end EMClassification.Tod3.SpinCompactness