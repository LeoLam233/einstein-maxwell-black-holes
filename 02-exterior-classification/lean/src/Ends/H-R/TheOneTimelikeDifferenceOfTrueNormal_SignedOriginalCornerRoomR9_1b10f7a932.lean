import TOD4_GRAPH_FACE_ACTUAL_SMOOTH_SYMMETRIC_SHRINK_R2
import C30RSeatEndsTheActualOrVirtualAngularZeroSectionOfEveryPositiveReturnRindlerPatchIsTotallyGeodesicForItsOwnSignedMetricAndItsTrueExteriorTimeDirectionIsStrictlyTimelikeR3
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency true
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
private theorem the_actual_coordinate_quadratic_evaluation_is_jointly_continuous_at_this_fixed_tensor_and_vector
 (Q:Cov2)(p v:E)(cont:∀i j,ContinuousAt (fun z=>Q z i j) p):
 ContinuousAt (fun w:E×E=>chartB Q w.1 w.2 w.2) (p,v):=by
   let f:E×E→ℝ:=fun w=>chartB Q w.1 w.2 w.2
   have r(i j:Ix4):ContinuousAt (fun w:E×E=>Q w.1 i j) (p,v):=by
     let a:E→ℝ:=fun z=>Q z i j
     let b:E×E→E:=Prod.fst
     have hb:ContinuousAt b (p,v):=continuousAt_fst
     have ha:ContinuousAt a (b (p,v)):=cont i j
     exact ha.comp hb
   have vv(i:Ix4):ContinuousAt (fun w:E×E=>w.2 i) (p,v):=by
     let b:E×E→E:=Prod.snd
     have hb:ContinuousAt b (p,v):=continuousAt_snd
     have ha:ContinuousAt (axisRead i) (b (p,v)):=(axisRead i).continuous.continuousAt
     exact ha.comp hb
   have b(i j:Ix4):ContinuousAt (fun w:E×E=>Q w.1 i j*(w.2 i*w.2 j)) (p,v):=
     (r i j).mul ((vv i).mul (vv j))
   let term:Ix4→Ix4→(E×E)→ℝ:=fun i j w=>Q w.1 i j*(w.2 i*w.2 j)
   have bc(i j:Ix4):ContinuousAt (term i j) (p,v):=b i j
   let row:Ix4→(E×E)→ℝ:=fun i w=>term i 0 w+term i 1 w+term i 2 w+term i 3 w
   have rc(i:Ix4):ContinuousAt (row i) (p,v):=(((bc i 0).add (bc i 1)).add (bc i 2)).add (bc i 3)
   have full:ContinuousAt (fun w:E×E=>row 0 w+row 1 w+row 2 w+row 3 w) (p,v):=(((rc 0).add (rc 1)).add (rc 2)).add (rc 3)
   have eq:f=(fun w:E×E=>row 0 w+row 1 w+row 2 w+row 3 w):=by
     funext w
     simp only [f,chartB_eval,Fin.sum_univ_four,row,term]
   rw [show (fun w:E×E=>chartB Q w.1 w.2 w.2)=_ from eq]
   exact full

private theorem jointPositivityOnCompactDirections {X V₀:Type*}[TopologicalSpace X][TopologicalSpace V₀]
 (f:X×V₀→ℝ)(p:X)(K:Set V₀)(kc:IsCompact K)(fc:∀v∈K,ContinuousAt f (p,v))
 (pos:∀v∈K,0<f (p,v)):∀ᶠ z in 𝓝 p,∀v∈K,0<f (z,v):=by
 let O:Set (X×V₀):=interior (f ⁻¹' Ioi 0)
 have good:({p}:Set X)×ˢK⊆O:=by
   rintro ⟨z,v⟩ ⟨hz,hv⟩
   have hz':z=p:=hz
   subst z
   have D:Tendsto f (𝓝 (p,v)) (𝓝 (f (p,v))):=fc v hv
   exact mem_interior_iff_mem_nhds.mpr (D (Ioi_mem_nhds (pos v hv)))
 obtain ⟨U,V,uo,_,pu,kv,box⟩:=generalized_tube_lemma isCompact_singleton kc isOpen_interior good
 filter_upwards [uo.mem_nhds (pu (mem_singleton p))] with z zu
 intro v vk
 have inO:(z,v)∈O:=box (show (z,v)∈U×ˢV from ⟨zu,kv vk⟩)
 have result:(z,v)∈f ⁻¹' Ioi (0:ℝ):=(show O⊆f ⁻¹' Ioi (0:ℝ) from interior_subset) inO
 exact result

private theorem uniformPositiveOnUnitDirections
 (Q:Cov2)(p:E)(cont:∀i j,ContinuousAt (fun z=>Q z i j) p)
 (positive:∀v:E,v≠0→v 0=v 1→0<chartB Q p v v):
 ∀ᶠ z in 𝓝 p,∀v∈(Metric.sphere (0:E) 1∩{v:E|v 0=v 1}),0<chartB Q z v v:=by
 classical
 let f:E×E→ℝ:=fun w=>chartB Q w.1 w.2 w.2
 have fc(v:E):ContinuousAt f (p,v):=the_actual_coordinate_quadratic_evaluation_is_jointly_continuous_at_this_fixed_tensor_and_vector Q p v cont
 let K:Set E:=Metric.sphere (0:E) 1∩{v:E|v 0=v 1}
 have ck:IsCompact K:=(isCompact_sphere (0:E) 1).inter_right (isClosed_eq (axisRead 0).continuous (axisRead 1).continuous)
 apply jointPositivityOnCompactDirections f p K ck (fun v _=>fc v)
 intro v vk
 have nv:‖v‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using vk.1
 have nz:v≠0:=by intro h;rw [h,norm_zero] at nv;norm_num at nv
 exact positive v nz vk.2

private theorem allDirectionsFromUnitDirections
 (Q:Cov2)(z:E)(unit:∀v∈(Metric.sphere (0:E) 1∩{v:E|v 0=v 1}),0<chartB Q z v v)
 (v:E)(nz:v≠0)(eq:v 0=v 1):0<chartB Q z v v:=by
 let K:Set E:=Metric.sphere (0:E) 1∩{v:E|v 0=v 1}
 let k:=‖v‖⁻¹
 have pos:0<k:=inv_pos.mpr (norm_pos_iff.mpr nz)
 have norm:‖k • v‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos];exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
 have kn:k • v∈K:=by
   refine ⟨?_,?_⟩
   · simpa only [Metric.mem_sphere,dist_zero_right] using norm
   · change k*v 0=k*v 1;rw [eq]
 have hit:0<chartB Q z (k • v) (k • v):=unit (k • v) kn
 have e : chartB Q z (k • v) (k • v)=k*(k*chartB Q z v v):=by
   calc
     _=k*((chartB Q z (k • v)) v):=(chartB Q z (k • v)).map_smul k v
     _=k*(k*chartB Q z v v):=congrArg (fun L:E→L[ℝ]ℝ=>k*L v) ((chartB Q z).map_smul k v)
 rw [e] at hit
 exact (mul_pos_iff_of_pos_left pos).mp ((mul_pos_iff_of_pos_left pos).mp hit)
private theorem negativeLinePersists (Q:Cov2)(p:E)(cont:∀i j,ContinuousAt (fun z=>Q z i j) p)
 (neg:chartB Q p (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0):
 ∀ᶠ z in 𝓝 p,chartB Q z (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0:=by
 let v:=eAxis 0-eAxis 1
 let V:E→E×E:=fun z=>(z,v)
 let f:E×E→ℝ:=fun w=>chartB Q w.1 w.2 w.2
 have hc:ContinuousAt V p:=(continuous_id.prodMk continuous_const).continuousAt
 have hf:ContinuousAt f (V p):=the_actual_coordinate_quadratic_evaluation_is_jointly_continuous_at_this_fixed_tensor_and_vector Q p v cont
 have C:ContinuousAt (f ∘ V) p:=ContinuousAt.comp hf hc
 exact C.eventually (Iio_mem_nhds neg)

private theorem negativeDeterminantPersists (Q:Cov2)(p:E)(cont:∀i j,ContinuousAt (fun z=>Q z i j) p)(det:(Q p).det<0):
 ∀ᶠ z in 𝓝 p,(Q z).det<0:=by
 have mc:ContinuousAt Q p:=continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>cont i j))
 let f:Matrix Ix4 Ix4 ℝ→ℝ:=Matrix.det
 have cf:Continuous f:=continuous_id.matrix_det
 have D:ContinuousAt (f∘Q) p:=ContinuousAt.comp cf.continuousAt mc
 exact D.eventually (Iio_mem_nhds det)

theorem the_difference_of_the_two_normal_axes_and_their_exact_three_dimensional_spatial_complement_keep_the_lorentz_signature_on_a_single_open_neighborhood
 (Q:Cov2)(p:E)(cont:∀i j,ContinuousAt (fun z=>Q z i j) p)
 (det:(Q p).det<0)(neg:chartB Q p (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0)
 (positive:∀v:E,v≠0→v 0=v 1→0<chartB Q p v v):
 ∀ᶠ z in 𝓝 p,(Q z).det<0 ∧ chartB Q z (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0 ∧
     ∀v:E,v≠0→v 0=v 1→0<chartB Q z v v:=by
 filter_upwards [negativeDeterminantPersists Q p cont det,negativeLinePersists Q p cont neg,uniformPositiveOnUnitDirections Q p cont positive] with z hz hn hs
 exact ⟨hz,hn,allDirectionsFromUnitDirections Q z hs⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_difference_of_the_two_normal_axes_and_their_exact_three_dimensional_spatial_complement_keep_the_lorentz_signature_on_a_single_open_neighborhood
