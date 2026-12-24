import TOD4_GRAPH_FACE_ACTUAL_SMOOTH_SYMMETRIC_SHRINK_R2
import C30RSeatEndsTheSameCommonSignedFiniteFaceReflectionOfTheOriginalParameterFamilyPaysEverySpacetimeWordOfItsErrorToArbitraryOrderUniformlyAllTheWayToTheOriginalAxisR2
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency true
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
private theorem compactActualDirectionPositivity {X V₀:Type*}[TopologicalSpace X][TopologicalSpace V₀]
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

private theorem allFromFixedThreePlaneUnit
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
local notation "Mtx" => Matrix Ix4 Ix4 ℝ

def originalFiniteFaceLorentzInertia (A:Mtx):Prop:=
 let B:=fun (_:E)=>A
 A.det<0 ∧ chartB B 0 (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0 ∧
 ∀v:E,v≠0→v 0=v 1→0<chartB B 0 v v

private theorem actualQuadraticCoefficientsAreJointlyContinuous :
 Continuous (fun w:Mtx×E=>chartB (fun _=>w.1) 0 w.2 w.2):=by
 let f:Mtx×E→ℝ:=fun w=>chartB (fun _=>w.1) 0 w.2 w.2
 have rc(i j:Ix4):Continuous (fun w:Mtx×E=>w.1 i j):=by
   let ij:Mtx→(Ix4→ℝ):=fun a=>a i
   have hi:Continuous ij:=continuous_apply i
   exact (continuous_apply j).comp (hi.comp continuous_fst)
 have vc(i:Ix4):Continuous (fun w:Mtx×E=>w.2 i):=(axisRead i).continuous.comp continuous_snd
 let term:Ix4→Ix4→Mtx×E→ℝ:=fun i j w=>w.1 i j*(w.2 i*w.2 j)
 have tc(i j:Ix4):Continuous (term i j):=(rc i j).mul ((vc i).mul (vc j))
 let row:Ix4→Mtx×E→ℝ:=fun i w=>term i 0 w+term i 1 w+term i 2 w+term i 3 w
 have qr(i:Ix4):Continuous (row i):=(((tc i 0).add (tc i 1)).add (tc i 2)).add (tc i 3)
 have full:Continuous (fun w=>row 0 w+row 1 w+row 2 w+row 3 w):=(((qr 0).add (qr 1)).add (qr 2)).add (qr 3)
 have eq:f=(fun w=>row 0 w+row 1 w+row 2 w+row 3 w):=by funext w; simp only [f,chartB_eval,Fin.sum_univ_four,row,term]
 change Continuous f
 rw [eq]
 exact full

theorem the_genuine_four_matrix_inertia_measured_by_its_own_fixed_negative_line_and_whole_complementary_positive_three_plane_is_an_open_physical_condition:
 IsOpen {A:Mtx|originalFiniteFaceLorentzInertia A}:=by
 rw [isOpen_iff_mem_nhds]
 intro M mat
 obtain ⟨det,neg,pos⟩:=mat
 let v₀:=eAxis 0-eAxis 1
 let f:Mtx×E→ℝ:=fun z=>chartB (fun _=>z.1) 0 z.2 z.2
 have hc:Continuous f:=actualQuadraticCoefficientsAreJointlyContinuous
 let K:Set E:=Metric.sphere (0:E) 1∩{v:E|v 0=v 1}
 have kc:IsCompact K:=(isCompact_sphere (0:E) 1).inter_right (isClosed_eq (axisRead 0).continuous (axisRead 1).continuous)
 have kp(v:E)(h:v∈K):0<f (M,v):=by
   have n:‖v‖=(1:ℝ):=by simpa only [Metric.mem_sphere,dist_zero_right] using h.1
   have nz:v≠0:=by intro r;rw [r,norm_zero] at n; norm_num at n
   exact pos v nz h.2
 have space:=compactActualDirectionPositivity f M K kc (fun _ _=>hc.continuousAt) kp
 have dt:Continuous Matrix.det := (continuous_id : Continuous (id:Mtx→Mtx)).matrix_det
 have nd:∀ᶠ Q in 𝓝 M,(Q:Mtx).det<0:=dt.continuousAt.eventually (Iio_mem_nhds det)
 let a:Mtx→Mtx×E:=fun Q=>(Q,v₀)
 have nc:Continuous (f∘a):=hc.comp (continuous_id.prodMk continuous_const)
 have nt:∀ᶠ Q in 𝓝 M,f (Q,v₀)<0:=nc.continuousAt.eventually (Iio_mem_nhds neg)
 filter_upwards [nd,nt,space] with Q Qd Qt Qs
 exact ⟨Qd,Qt,allFromFixedThreePlaneUnit (fun _=>Q) 0 Qs⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_four_matrix_inertia_measured_by_its_own_fixed_negative_line_and_whole_complementary_positive_three_plane_is_an_open_physical_condition
