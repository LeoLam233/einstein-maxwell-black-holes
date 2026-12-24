import TOD2_REALIZATION_KN_ACTUAL_SAME_MARKED_END_READS_TRUE_REST_MASS_R6_M4
import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_ORIENTATION_COCYCLE

/-! Any actual Kerr--Newman matching sends the normalized raw
selected end to arbitrarily large Boyer--Lindquist radius, including
extreme parameters, from the actual source Killing norm alone. No
choice of axis orientation, cutoff chart or constant time slice is
built into this recognition. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_every_bounded_radial_cylinder_has_a_positive_stationary_norm_gap
    (p:KNParameters) (B:ℝ) :
    ∃ε>0,∀z:p.Point,z.2.1.val≤B →
      ε≤|p.metric z ((1:ℝ),0,0) ((1:ℝ),0,0)+1| := by
  let D:=B^2+p.spin^2+1
  have d0:0<D:=by dsimp [D];positivity
  have m2:0<p.mass^2:=sq_pos_of_pos p.mass_pos
  refine ⟨p.mass^2/D,div_pos m2 d0,?_⟩
  intro z zb
  let r:=z.2.1.val
  let n:=z.2.2.val
  let σ:=p.sigma r n
  have ge:p.mass≤p.outerRadius:=le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have mr:p.mass<r:=ge.trans_lt z.2.1.property
  have r0:0<r:=p.mass_pos.trans mr
  have sp0:0≤p.spin^2*(n 2)^2:=mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have σ0:0<σ:=add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) sp0
  have norm: (∑i:Ix3,(n i)^2)=1:=by simpa only [spatialDot,pow_two] using z.2.2.property
  have nu:(n 2)^2≤1:= norm ▸ (Finset.single_le_sum (f:=fun j:Ix3=>(n j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ 2))
  have rr:r^2≤B^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr zb) (add_nonneg r0.le (r0.le.trans zb))]
  have σD:σ≤D:=by
    have h:=mul_le_mul_of_nonneg_left nu (sq_nonneg p.spin)
    dsimp [σ,sigma,D]
    linarith only [rr,h]
  have q:p.qsq≤p.mass^2:=by
    unfold qsq
    linarith only [p.discriminant_nonneg,sq_nonneg p.spin]
  have low:p.mass^2≤2*p.mass*r-p.qsq:=by nlinarith only [q,mul_nonneg p.mass_pos.le (sub_nonneg.mpr mr.le)]
  have actual:p.metric z ((1:ℝ),0,0) ((1:ℝ),0,0)+1=(2*p.mass*r-p.qsq)/σ:=by
    calc _ = (p.spin^2*(1-(n 2)^2)-p.delta r)/σ+1 :=by simp [metric,axisForm,spatialDot,r,n,σ]
         _ = _ :=by
           field_simp [σ0.ne']
           dsimp [σ,sigma,delta]
           ring
  have h1:=div_le_div_of_nonneg_left m2.le σ0 σD
  have h2:=div_le_div_of_nonneg_right low σ0.le
  exact (h1.trans h2).trans (actual ▸ le_abs_self _)

theorem kn_actual_same_original_Killing_norm_marks_the_unbounded_radial_end
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α:ℝ)
    (norm:NormalizesAtEnd H α) (f:M→KNCarrier)
    (reads:∀y∈H.outside,∃hy:f y∈KNregion p,H.g y (α • H.T y) (α • H.T y)=
      p.metric (KNchartPoint p hy) ((1:ℝ),0,0) ((1:ℝ),0,0)) :
    ∀B:ℝ,∃R:ℝ,∀x:SpaceModel,R<‖x‖→B<(f (H.selectedEnd.ι x)).2.1 := by
  intro B
  obtain ⟨ε,e0,gap⟩:=p.kn_actual_every_bounded_radial_cylinder_has_a_positive_stationary_norm_gap B
  obtain ⟨R,rH,far⟩:=norm.2 ε e0
  refine ⟨R,?_⟩
  intro x X
  let q:H.FarLabel:=⟨x,rH.trans_lt X⟩
  have out:H.selectedEnd.ι x∈H.outside:=by
    change H.selectedEnd.ι q.val∈H.outside
    rw [←H.actualTailCut_val q];exact (H.actualTailCut q).val.property
  obtain ⟨hy,eq⟩:=reads _ out
  have a:=far x X
  change |H.g (H.selectedEnd.ι x) (α • H.T (H.selectedEnd.ι x)) (α • H.T (H.selectedEnd.ι x))+1|<ε at a
  rw [eq] at a
  by_contra no
  exact (not_le_of_gt a) (gap (KNchartPoint p hy) (le_of_not_gt no))
end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_every_bounded_radial_cylinder_has_a_positive_stationary_norm_gap
#print axioms EMClassification.KNParameters.kn_actual_same_original_Killing_norm_marks_the_unbounded_radial_end
