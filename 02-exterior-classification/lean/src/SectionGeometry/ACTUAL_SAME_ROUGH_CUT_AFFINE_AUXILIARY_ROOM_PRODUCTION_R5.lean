import TOD4_S1_ACTUAL_AFFINE_AND_ROUGH_COMMON_CLOSED_CLOCK_ROOMS_R2
import TOD6_HORIZON_ACTUAL_CUT_DOUBLED_SAMPLE_TRUE_FUTURE_NULL_R2
import TOD6_HORIZON_ACTUAL_CUT_ROUGH_LOCAL_AFFINE_CLOCK_POSITIVE_AE_R4
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_INTERVAL_ENERGY

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- All local analytic data for one true auxiliary-time normalization
come from the very same old cut curve and the true metric. The real
null square and future time sign are retained on the whole selected
closed affine interval, not just at one chosen sample. -/
theorem ClassificationInput.actualS1_same_old_cut_true_affine_auxiliary_room
    (H : ClassificationInput (M:=M) (S:=S)) (V : (p : M)→TVec p) (p : M)
    {O : Set SpaceTimeModel} (ho : O⊆(extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (CV : ChartCone (coordTensor H.g p) O (writtenTime V p))
    (hG : RegularSpray (coordTensor H.g p) O)
    (auxC : ContinuousOn (H.originalAuxiliaryNullMetric V p) O)
    (timeC : ContinuousOn (writtenTime H.timeDirection p) O)
    (q : ℝ→SpaceTimeModel) (a b t : ℝ) (T : t∈Ioo a b)
    (Q : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r q a b)
    (cut : ∀ s∈Icc a b,(extChartAt STModel p).symm (q s)∈closure (range H.cut.inclusion))
    (distinct : ∀ s∈Ioo a b,q a≠q s) :
    let v := B.log (q a) (q t)
    let L := InnerProductSpace.toDual ℝ SpaceTimeModel v
    let τ := fun s=>L (B.log (q a) (q s))/L v/2
    let I := A.unitArc (q a,(2:ℝ) • v)
    let D := fun r=>Real.sqrt (H.originalAuxiliaryNullMetric V p (I r).1 (I r).2 (I r).2)
    ∃ α β m l h : ℝ,(0<m) ∧ t∈Ioo l h ∧ τ t∈Ioo α β ∧ Icc l h⊆Icc a b ∧
      MapsTo τ (Icc l h) (Icc α β) ∧
      (∃ N : NNReal,LipschitzOnWith N τ (Icc l h)) ∧
      EqOn q ((Prod.fst∘I)∘τ) (Icc l h) ∧
      (∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo l h→∃ u≥0,HasDerivAt τ u s) ∧
      TrueGeodesicArc (coordTensor H.g p) O I (Icc α β) ∧ ContinuousOn D (Icc α β) ∧
      ∀ r∈Icc α β,m≤D r ∧ chartB (coordTensor H.g p) (I r).1 (I r).2 (I r).2=0 ∧
        chartB (coordTensor H.g p) (I r).1 (I r).2 (writtenTime H.timeDirection p (I r).1)<0 := by
  dsimp only
  let v := B.log (q a) (q t)
  let L := InnerProductSpace.toDual ℝ SpaceTimeModel v
  let τ := fun s=>L (B.log (q a) (q s))/L v/2
  let I := A.unitArc (q a,(2:ℝ) • v)
  let D := fun r=>Real.sqrt (H.originalAuxiliaryNullMetric V p (I r).1 (I r).2 (I r).2)
  let J := Ioo (-1:ℝ) 1
  let r₀ : ℝ := (1:ℝ)/2
  obtain ⟨⟨N,NL⟩,τt,arc,Qread⟩ := H.actual_cut_rough_trace_same_local_true_affine_arc p ho B C hG q T Q cut distinct
  have arJ : TrueGeodesicArc (coordTensor H.g p) O I J :=
    fun r R=>arc r (Ioo_subset_Icc_self R)
  have rJ : r₀∈J := by norm_num [r₀,J]
  have positivity := H.actual_cut_rough_arc_sample_has_positive_aux_density V p ho B C hG q T Q cut distinct CV
  obtain ⟨u,w,m,base,m0,inc,Dc,Dl⟩ :=
    Tod4.actualS1_own_affine_arc_has_small_closed_positive_auxiliary_density_room
      (coordTensor H.g p) O I J isOpen_Ioo (H.originalAuxiliaryNullMetric V p) auxC r₀ rJ arJ positivity
  obtain ⟨_,null,future⟩ := H.actual_cut_doubled_sample_is_true_future_null p ho B C q T Q (distinct t T) cut
  have Ic : ContinuousOn I J := fun r R=>(arJ r R).2.continuousAt.continuousWithinAt
  let F := fun r=>chartB (coordTensor H.g p) (I r).1 (I r).2 (writtenTime H.timeDirection p (I r).1)
  have Gc : ContinuousOn (chartB (coordTensor H.g p)) O :=
    (actualChartB_smooth H.g H.g_smooth p).continuousOn.mono ho
  have Fc : ContinuousOn F J :=
    ((Gc.comp Ic.fst (fun r R=>(arJ r R).1)).clm_apply Ic.snd).clm_apply
      (timeC.comp Ic.fst (fun r R=>(arJ r R).1))
  have Nbr : {r | r∈Ioo u w ∧ F r<0}∈𝓝 r₀ := (show ∀ᶠ r in 𝓝 r₀,r∈Ioo u w from isOpen_Ioo.mem_nhds base).and
    (((Fc r₀ rJ).continuousAt (isOpen_Ioo.mem_nhds rJ)).eventually (Iio_mem_nhds future))
  obtain ⟨e,e0,E⟩ := Metric.mem_nhds_iff.mp Nbr
  let α := r₀-e/2
  let β := r₀+e/2
  have ab : r₀∈Ioo α β := by
    exact ⟨by dsimp only [α]; linarith only [e0],by dsimp only [β]; linarith only [e0]⟩
  have Aroom (r : ℝ) (R : r∈Icc α β) : r∈Ioo u w ∧ F r<0 := by
    apply E
    rw [mem_ball,Real.dist_eq,abs_lt]
    have h₁ := R.1
    have h₂ := R.2
    dsimp only [α,β] at h₁ h₂
    have L₁ : r₀-e<r := (sub_lt_sub_left (half_lt_self e0) r₀).trans_le h₁
    have L₂ : r<r₀+e := h₂.trans_lt (by linarith only [e0])
    have M₁ := sub_lt_sub_right L₁ r₀
    have M₂ := sub_lt_sub_right L₂ r₀
    rw [show r₀-e-r₀= -e by abel] at M₁
    rw [show r₀+e-r₀=e by abel] at M₂
    exact ⟨M₁,M₂⟩
  have Asub : Icc α β⊆Icc u w := fun r R=>Ioo_subset_Icc_self (Aroom r R).1
  have τC : ContinuousAt τ t :=
    ((show LipschitzOnWith N τ (Icc a b) from NL).continuousOn t (Ioo_subset_Icc_self T)).continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds T) Ioo_subset_Icc_self)
  obtain ⟨δ,δ0,δsub,P⟩ := H.actual_cut_rough_local_affine_clock_positive_ae p ho B C hG q T Q cut distinct
  have η : τ t∈Ioo α β := by rw [show τ t=r₀ from τt]; exact ab
  have near : ∀ᶠ s in 𝓝 t,s∈ball t δ ∧ q s=(I (τ s)).1 := by
    filter_upwards [(show ∀ᶠ s in 𝓝 t,s∈ball t δ from isOpen_ball.mem_nhds (mem_ball_self δ0)),
      Qread] with s S E
    exact ⟨S,E.2.2⟩
  obtain ⟨l,h,Tl,hU,hI,hread⟩ := Tod4.actualS1_same_physical_rough_arc_fits_one_closed_affine_time_room
    q (Prod.fst∘I) τ (ball t δ) t α β τC η near
  have Hsub : Icc l h⊆Icc a b := hU.trans (δsub.trans Ioo_subset_Icc_self)
  refine ⟨α,β,m,l,h,m0,Tl,η,Hsub,hI,⟨N,NL.mono Hsub⟩,hread,?_,
    fun r R=>arJ r (inc (Asub R)),Dc.mono Asub,?_⟩
  · filter_upwards [P] with s S H
    obtain ⟨a,A,D⟩ := S (hU (Ioo_subset_Icc_self H))
    exact ⟨a,A.le,D⟩
  · intro r R
    have E := arc.energy_eq_on_original_interval
      (actualRegularWrittenMetric H.g H.g_smooth H.lorentz p ho)
      (Ioo_subset_Icc_self (inc (Asub R))) (Ioo_subset_Icc_self rJ)
    exact ⟨Dl r (Asub R),E.trans null,(Aroom r R).2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_old_cut_true_affine_auxiliary_room
