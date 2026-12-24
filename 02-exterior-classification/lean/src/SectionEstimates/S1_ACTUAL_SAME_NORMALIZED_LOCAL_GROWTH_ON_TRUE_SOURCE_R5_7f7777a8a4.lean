import TOD4_TOD5_S1_ACTUAL_REAL_DISPLACED_TIMED_ARC_YIELDS_ONE_LIFTED_PATH_WITH_HALF_CLOCK_LENGTH_R4
import TOD4_TOD5_S1_ACTUAL_NORMALIZED_BRANCH_RADIAL_MEAN_KEEPS_GROWTH_AND_TRUE_SIGNS
import TOD4_S1_ACTUAL_SAME_PHYSICAL_BOUNDED_LSC_VALUE_LOCAL_NORMALIZED_SMOOTHER_R3
import TOD4_S1_ACTUAL_TEMPORAL_PARALLEL_SAME_RADIAL_AVERAGE_R2

open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2300000 in
/-- The same local genuine normalized radial integral increases at
least half the original clock speed. Its displaced path is registered
using one actual separated inverse room. Values supplied by any other
sheet at the same event do not enter the derivative comparison. -/
theorem ClassificationInput.actualS1_same_normalized_radial_averaging_gains_half_of_the_actual_clock
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (ε : ℝ)
    (O : Set M) (p : M) (R : ActualS1AuxiliaryBorelRoom H V O p)
    (π : X→M) (W : Set X) (B : OpenPartialHomeomorph X M) (BW : B.source⊆W) (read : EqOn π B B.source)
    (KT : ∀ y∈B.target,H.g y (V y) (V y)<0)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y)
    (h : W→ℝ)
    (growth : ∀ a b : W,∀ l,ActualS1LiftedNativeWiderPath H V ε π W a.val b.val l→h a+l≤h b)
    (a : M→ℝ) (aS : LowerSemicontinuous a) (D : ℝ) (D0 : 0≤D) (aB : ∀ y,0≤a y ∧ a y≤D)
    (aR : ∀ y : B.target,a y.val=h ⟨B.symm y.val,BW (B.map_target y.property)⟩)
    (ψ : ℝ→ℝ) (ψ0 : ∀ t,0≤ψ t) (r : ℝ) (r0 : 0<r)
    (x v : ℝ→SpaceTimeModel) (P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel) :
    let g := H.actualS1AuxiliaryWrittenMetric V p
    let O' := actualS1AuxiliaryNativeTube p O
    let ρ := fun u=>actualS1MetricRadialDensity g ψ (x 0,u)
    let _e := extChartAt STModel p
    let E := R.A.exp
    let Q := H.actualS1NativeOpenWiderPhysicalPhase V ε p B.target
    Integrable ρ volume → 0<∫ u,ρ u →
    (∀ u≠(0:SpaceTimeModel),0<chartB g (x 0) u u) →
    ContinuousOn (chartGamma g) O' →
    (∀ t∈Icc (0:ℝ) r,x t∈O') →
    (∀ t∈Icc (0:ℝ) r,HasDerivAt x (v t) t) → ContinuousOn v (Icc (0:ℝ) r) →
    (∀ t∈Icc (0:ℝ) r,HasDerivAt P ((-chartGamma g (x t) (v t)).comp (P t)) t) →
    (∀ t∈Icc (0:ℝ) r,∀ u w,chartB g (x t) (P t u) (P t w)=chartB g (x 0) u w) →
    (∀ t∈Icc (0:ℝ) r,∀ u,0<ρ u→(x t,P t u)∈R.A.domain) →
    (∀ t∈Icc (0:ℝ) r,∀ u,0<ρ u→
      let z := actualS1TemporalExpDisplacedPhase g E ((x t,v t),P t u)
      z∈Q ∧ (1/4:ℝ)<H.originalAuxiliaryNullMetric V p z.1 z.2 z.2) →
    ∀ (F : ℝ→ℝ) (d : ℝ),HasDerivAt F d 0 →
      (∀ t∈Icc (0:ℝ) r,F t=(R.average ψ a (x t))/(R.mass ψ (x t))) →
      (1/2:ℝ)≤d := by
  classical
  intro g O' ρ e E Q Iρ m0 pos Γ X xD vC pD pair domain arc F d FD FR
  have ρ0 (u : SpaceTimeModel) : 0≤ρ u := mul_nonneg (Real.sqrt_nonneg _) (ψ0 _)
  let Z (t : ℝ) : Set SpaceTimeModel := {u | (x t,P t u)∈R.A.domain}
  have zC (t : ℝ) : Continuous (fun u : SpaceTimeModel=>(x t,P t u)) :=
    continuous_const.prodMk (P t).continuous
  have Zo (t : ℝ) : IsOpen (Z t) := R.A.domain_open.preimage (zC t)
  have ES : ContDiffOn ℝ 1 E R.A.domain :=
    fun z Z=>((R.A.joint_regular Z).snd.of_le (by simp)).contDiffWithinAt
  let A (t : ℝ) (u : Z t) := a (e.symm (E (x t,P t u.val)))
  let j := fun t=>actualS1ValueZeroOff (Z t) (A t)
  have a1 (t : ℝ) (u : Z t) : E (x t,P t u.val)∈e.target :=
    (R.exp_of_true_domain_in_original_tube u.property).1
  have AS (t : ℝ) : LowerSemicontinuous (A t) := by
    have ep : ContinuousOn (fun u : SpaceTimeModel=>E (x t,P t u)) (Z t) :=
      ES.continuousOn.comp (zC t).continuousOn (fun _ U=>U)
    have map : MapsTo (fun u : SpaceTimeModel=>E (x t,P t u)) (Z t) e.target :=
      fun u U=>a1 t ⟨u,U⟩
    have c : Continuous (fun u : Z t=>e.symm (E (x t,P t u.val))) :=
      continuousOn_iff_continuous_domRestrict.mp ((continuousOn_extChartAt_symm p).comp ep map)
    intro u a₀ T
    exact c.continuousAt.tendsto.eventually (aS _ _ T)
  have jS (t : ℝ) : LowerSemicontinuous (j t) :=
    actualS1_same_nonnegative_path_value_zero_extension_is_lsc _ (Zo t) (A t) (AS t)
      (fun u=>(aB _).1)
  have jB (t : ℝ) (u : SpaceTimeModel) : 0≤j t u ∧ j t u≤D := by
    by_cases U : u∈Z t
    · simpa only [j,actualS1ValueZeroOff,dite_eq_left U,A] using aB (e.symm (E (x t,P t u)))
    · simpa only [j,actualS1ValueZeroOff,dite_eq_right U] using And.intro (le_rfl : (0:ℝ)≤0) D0
  have jr (t : ℝ) (T : t∈Icc (0:ℝ) r) (u : SpaceTimeModel) (U : 0<ρ u) :
      j t u=a (e.symm (E (x t,P t u))) := by
    have H : u∈Z t := domain t T u U
    simp only [j,actualS1ValueZeroOff,dite_eq_left H,A]
  have measure (t : ℝ) (T : t∈Icc (0:ℝ) r) :
      ∀ (w : SpaceTimeModel→ℝ),
        (∫ u,actualS1MetricRadialDensity g ψ (x t,u)*w u)=∫ u,ρ u*w (P t u) := by
    let L := (LinearEquiv.ofBijective (P t).toLinearMap
        (actualS1_auxiliary_original_parallel_operator_is_bijective g (x 0) (x t) (P t)
          pos (pair t T))).toContinuousLinearEquiv
    intro w
    exact actualS1_metric_radial_integral_preserved_by_original_parallel g (x 0) (x t)
      L (pair t T) ψ w
  have integral (t : ℝ) (T : t∈Icc (0:ℝ) r) :
      F t=(∫ u,ρ u*j t u)/(∫ u,ρ u) := by
    have ma : (R.mass ψ (x t))=∫ u,ρ u := by
      simpa only [ActualS1AuxiliaryBorelRoom.mass,mul_one] using measure t T (fun _=>1)
    have aa : (R.average ψ a (x t))=∫ u,ρ u*j t u := by
      change (∫ u,actualS1MetricRadialDensity g ψ (x t,u)*a (e.symm (E (x t,u))))=_
      rw [measure t T (fun u=>a (e.symm (E (x t,u))))]
      apply integral_congr_ae
      filter_upwards with u
      by_cases U : 0<ρ u
      · rw [jr t T u U]
      · rw [le_antisymm (le_of_not_gt U) (ρ0 u),zero_mul,zero_mul]
    rw [FR t T,ma,aa]
  have t0 : (0:ℝ)∈Icc (0:ℝ) r := ⟨le_rfl,r0.le⟩
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) r := by
    have Z : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
    have M : ∀ᶠ t in 𝓝 (0:ℝ),t<r := Iio_mem_nhds r0
    exact Z.and (M.filter_mono nhdsWithin_le_nhds)
  refine actualS1_same_normalized_branch_mean_retains_original_right_growth
    volume ρ Iρ ρ0 m0 j D jB (fun t=>(jS t).measurable.aestronglyMeasurable) F d (1/2) FD
    (integral 0 t0) (near.mono (fun t T=>integral t ⟨T.1.le,T.2.le⟩)) ?_
  filter_upwards [near] with t T
  filter_upwards with u
  intro U
  have inside (s : ℝ) (S : s∈Icc (0:ℝ) t) : s∈Icc (0:ℝ) r := ⟨S.1,S.2.trans T.2.le⟩
  let P' := actualS1_displaced_auxiliary_parallel_path_piece g O' E R.A.domain Q R.A.domain_open ES Γ
    t T.1 x v P (fun s S=>X s (inside s S)) (fun s S=>xD s (inside s S))
    (vC.mono (fun s S=>inside s S)) (fun s S=>pD s (inside s S)) u
    (fun s S=>domain s (inside s S) u U) (fun s S=>(arc s (inside s S) u U).1)
  have f (s : ℝ) (S : s∈Icc (0:ℝ) P'.b) :
      (1/4:ℝ)<H.originalAuxiliaryNullMetric V p (P'.x s) (P'.v s) (P'.v s) :=
    (arc s (inside s S) u U).2
  obtain ⟨l,L,path⟩ := H.actualS1_same_displaced_timed_arc_pays_a_true_lifted_path_of_at_least_half_clock
    V ε π W B BW read p P' f KT VS
  let τ := fun s=>e.symm (E (x s,P s u))
  have y (s : ℝ) (S : s∈Icc (0:ℝ) r) : τ s∈B.target := (arc s S u U).1.2.1
  let start : W := ⟨B.symm (τ 0),BW (B.map_target (y 0 t0))⟩
  let stop : W := ⟨B.symm (τ t),BW (B.map_target (y t ⟨T.1.le,T.2.le⟩))⟩
  have P'' : ActualS1LiftedNativeWiderPath H V ε π W start.val stop.val l := path
  have F' := growth start stop l P''
  have R₀ : j 0 u=h start := (jr 0 t0 u U).trans (aR ⟨τ 0,y 0 t0⟩)
  have R₁ : j t u=h stop := (jr t ⟨T.1.le,T.2.le⟩ u U).trans (aR ⟨τ t,y t ⟨T.1.le,T.2.le⟩⟩)
  rw [R₀,R₁]
  change t/2≤l at L
  linarith only [F',L]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_normalized_radial_averaging_gains_half_of_the_actual_clock
