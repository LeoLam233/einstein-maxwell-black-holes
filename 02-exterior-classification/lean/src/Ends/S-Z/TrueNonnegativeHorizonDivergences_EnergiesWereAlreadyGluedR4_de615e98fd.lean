import C30RSeatEndsTheActualAngularMassCurrentActingOnOneSmoothCompactPhysicalTestPaysItsOwnDerivativeAndDivergenceInTheUnchangedVolumeR4
import Mathlib.Geometry.Manifold.PartitionOfUnity
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "EC" => 𝓘(ℝ,LabelPlane)
local notation "RC" => 𝓘(ℝ,ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]

private theorem originalSumDerivative {ι:Type*}(N:Finset ι)(w:ι→C→ℝ)
 (x:C)(hs:∀i,ContMDiff PC RC ∞ (w i)):
 HasMFDerivAt PC RC (fun y:C=>∑i∈N,w i y) x (∑i∈N,(show TangentSpace PC x →L[ℝ] ℝ from mfderiv PC RC (w i) x)):=by
 classical
 let L:ι→(TangentSpace PC x →L[ℝ] ℝ):=fun j=>mfderiv PC RC (w j) x
 change HasMFDerivAt PC RC (fun y:C=>∑i∈N,w i y) x (∑i∈N,L i)
 induction N using Finset.induction_on with
 | empty=>
   have f:(fun y:C=>∑i∈(∅:Finset ι),w i y)=fun _=>0:=funext (fun y=>Finset.sum_empty)
   rw [f,show (∑i∈(∅:Finset ι),L i)=0 from Finset.sum_empty]
   exact hasMFDerivAt_const (I:=PC) (I':=RC) (0:ℝ) x
 | @insert i N hi ih=>
   have f:(fun y:C=>∑j∈insert i N,w j y)=w i+(fun y=>∑j∈N,w j y):=funext (fun y=>Finset.sum_insert hi)
   rw [f,show (∑j∈insert i N,L j)=L i+∑j∈N,L j from Finset.sum_insert hi]
   exact (((hs i x).mdifferentiableAt (by simp)).hasMFDerivAt.add ih)

private theorem weightedSum {ι:Type*}[Fintype ι](w f:ι→ℝ)(e:ℝ)
 (wn:(∑i:ι,w i)=1)(fn:(0:ℝ)=(∑i:ι,f i)):e=(∑i:ι,(w i*e+f i)):=by
 rw [Finset.sum_add_distrib,←Finset.sum_mul,wn,←fn,one_mul,add_zero]

private theorem evalSum {ι:Type*}[Fintype ι]{V:Type*}[TopologicalSpace V][AddCommMonoid V][Module ℝ V]
 (L:ι→V →L[ℝ] ℝ)(v:V)(hz:(0:V →L[ℝ] ℝ)=∑i,L i): (0:ℝ)=∑i,L i v:=by
 have h:=DFunLike.congr_fun hz v
 simpa only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.sum_apply] using h

/-- Pointwise vanishing on every local chart. A finite partition on the
actual angular manifold is chosen so only the requested chart contributes
at the requested point. No compatibility of the local energy scalars is
assumed, only that the density currents read one physical vector. -/
theorem every_nonnegative_written_charged_energy_of_the_same_physical_angular_current_vanishes_on_its_own_entire_chart_without_presuming_an_invariant_scalar_energy
 [IsManifold PC ∞ C][T2Space C][CompactSpace C]
 [MeasurableSpace C][BorelSpace C](A:ActualOriginalAngleMetricAtlas C)(μ:Measure C)[IsFiniteMeasure μ]
 (read:∀i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
 (pos:∀i z,z∈(A.chart i).target→0<A.realDensity i z)
 (es:∀i,ContMDiffOn PC EC ∞ (A.chart i) (A.chart i).source)
 (bs:∀i,ContMDiffOn EC PC ∞ (A.chart i).symm (A.chart i).target)
 (α:Fin 2→LabelPlane)(J:C→Fin 2→LabelPlane→ℝ)
 (reg:∀i l,ContDiffOn ℝ 1 (J i l) (A.chart i).target)
 (X:∀x:C,TangentSpace PC x)
 (frame:∀i x,x∈(A.chart i).source→(∑l:Fin 2,J i l (A.chart i x) • α l)=
      A.realDensity i (A.chart i x) • (mfderiv PC EC (A.chart i) x) (X x))
 (E:C→C→ℝ)(ec:∀i,ContinuousOn (E i) (A.chart i).source)
 (nneg:∀i x,x∈(A.chart i).source→0≤E i x)
 (div:∀i z,z∈(A.chart i).target→(∑l:Fin 2,fderiv ℝ (J i l) z (α l))=A.realDensity i z*E i ((A.chart i).symm z)):
 ∀i x,x∈(A.chart i).source→E i x=0:=by
 classical
 have dc(φ:C→ℝ)(ph:ContMDiff PC RC ∞ φ):Continuous (fun x=>(show ℝ from mfderiv PC RC φ x (X x))):=by
   rw [continuous_iff_continuousAt]
   intro i
   let e:=A.chart i
   let η:=φ∘e.symm
   let d:=A.realDensity i
   let q:=fun z=>∑l:Fin 2, (fderiv ℝ η z (α l))*J i l z
   have near(i':C)(v:i'∈e.source):
       (show ℝ from mfderiv PC RC φ i' (X i'))=(q (e i'))/(d (e i')):=by
     have calc':=a_smooth_physical_angular_test_reads_its_own_derivative_against_the_genuine_vector_in_an_actual_written_density_chart e i' v ((es i).contMDiffAt (e.open_source.mem_nhds v) |>.mdifferentiableAt (by simp)) ((bs i).contMDiffAt (e.open_target.mem_nhds (e.map_source v)) |>.mdifferentiableAt (by simp)) φ ph X (d (e i')) α (fun l=>J i l (e i')) (frame i i' v)
     apply (eq_div_iff (pos i _ (e.map_source v)).ne').mpr
     exact (mul_comm ..).trans calc'.symm
   have src:i∈e.source:=A.centered i
   have tgt:e i∈e.target:=e.map_source src
   have ηs:ContDiffAt ℝ ∞ η (e i):=contMDiffAt_iff_contDiffAt.mp ((ph _).comp _ ((bs i).contMDiffAt (e.open_target.mem_nhds tgt)))
   have cf(l:Fin 2):ContinuousAt (fun z=>fderiv ℝ η z (α l)*J i l z) (e i):=
     ((ηs.fderiv_right (m:=0) (by simp)).clm_apply contDiffAt_const).continuousAt.mul (((reg i l).contDiffAt (e.open_target.mem_nhds tgt)).continuousAt)
   have cq:ContinuousAt q (e i):=by simpa only [q,Fin.sum_univ_two,Pi.add_def] using (cf 0).add (cf 1)
   have den:ContinuousAt d (e i):=(A.densityContinuous i).continuousAt (e.open_target.mem_nhds tgt)
   have point:ContinuousAt (fun j=>q (e j)/d (e j)) i:= (cq.div den (pos i _ tgt).ne').comp (e.continuousOn.continuousAt (e.open_source.mem_nhds src))
   exact point.congr (e.open_source.eventually_mem src |>.mono (fun x hx=>(near x hx).symm))
 intro i₀ x₀ x₀s
 let V(i:C):Set C:=if i=i₀ then (A.chart i).source else (A.chart i).source ∩ {x₀}ᶜ
 have os(i:C):IsOpen (V i):=by
   by_cases h:i=i₀
   · simpa [V,h] using (A.chart i).open_source
   · simpa [V,h] using (A.chart i).open_source.inter (isClosed_singleton (x:=x₀)).isOpen_compl
 have vs(i:C):V i⊆(A.chart i).source:=by
   by_cases h:i=i₀
   · simpa only [V,if_pos h] using (Subset.rfl : (A.chart i).source ⊆ (A.chart i).source)
   · simpa only [V,if_neg h] using (inter_subset_left (s:=(A.chart i).source) (t:={x₀}ᶜ))
 have vc:univ⊆⋃i:C,V i:=by
   intro x hx
   by_cases f:x=x₀
   · exact mem_iUnion.mpr ⟨i₀,by simpa [V,f] using x₀s⟩
   · refine mem_iUnion.mpr ⟨x,?_⟩
     by_cases h:x=i₀
     · simpa only [V,if_pos h] using A.centered x
     · simpa only [V,if_neg h] using (show x∈(A.chart x).source∩{x₀}ᶜ from ⟨A.centered x,by simpa using f⟩)
 obtain ⟨N,cov⟩:=isCompact_univ.elim_finite_subcover V os vc
 let U:=fun j:↥N=>V j.val
 have cover:univ⊆⋃i:↥N,U i:=by
   intro x hx;obtain ⟨j,u⟩:=mem_iUnion.mp (cov hx);obtain ⟨jn,xj⟩:=mem_iUnion.mp u
   exact mem_iUnion.mpr ⟨⟨j,jn⟩,xj⟩
 obtain ⟨χ,sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate PC isClosed_univ U (fun i=>os i.val) cover
 let w:=fun (i:↥N)(x:C)=>χ i x
 have ws(i:↥N):ContMDiff PC RC ∞ (w i):=(χ i).contMDiff
 have one(x:C):(∑i,w i x)=1:=by simpa only [finsum_eq_sum_of_fintype,w] using χ.sum_eq_one (mem_univ x)
 let p:=fun (j:↥N)(x:C)=>w j x*E j.val x
 have hsrc(j:↥N):tsupport (w j)⊆(A.chart j.val).source:=(sub j).trans (vs j.val)
 have pc(j:↥N):Continuous (p j):=by
   rw [continuous_iff_continuousAt]
   intro x
   by_cases hx:x∈(A.chart j.val).source
   · exact (ws j).continuous.continuousAt.mul ((ec j.val).continuousAt ((A.chart j.val).open_source.mem_nhds hx))
   · have off:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hx (hsrc j h))
     apply (continuousAt_const (y:=(0:ℝ))).congr
     filter_upwards [off] with y hy
     change w j y = (0:ℝ) at hy
     change 0=w j y*E j.val y
     rw [hy,zero_mul]
 have pn(j:↥N)(x:C):0≤p j x:=by
   by_cases hx:x∈(A.chart j.val).source
   · exact mul_nonneg (χ.nonneg j x) (nneg j.val x hx)
   · rw [show p j x=w j x*E j.val x from rfl,image_eq_zero_of_notMem_tsupport (fun h=>hx (hsrc j h)),zero_mul]
 let h:=fun (i:↥N)(x:C)=>p i x+(show ℝ from mfderiv PC RC (w i) x (X x))
 have hc(i:↥N):Continuous (h i):=(pc i).add (dc _ (ws i))
 have integral(i:↥N):(∫x,h i x ∂μ)=0:=
     the_original_angular_vector_and_its_actual_local_coordinate_divergence_pay_the_full_compact_test_identity_in_their_own_metric_measure A μ read i.val (w i) (ws i) isClosed_closure.isCompact (hsrc i) (E i.val) X (hc i).measurable α (J i.val) (es i.val) (bs i.val) (reg i.val) (frame i.val) (div i.val)
 let V₀(x:C):ℝ:=∑j:↥N,p j x
 have sum(x:C):V₀ x=∑i,h i x:=by
   let L:↥N→(TangentSpace PC x →L[ℝ] ℝ):=fun i=>mfderiv PC RC (w i) x
   have base:=originalSumDerivative (N:=Finset.univ) w x ws
   have funEq:(fun y=>∑i,w i y)=(fun _=>(1:ℝ)):=funext one
   have der:=base.mfderiv
   rw [funEq,mfderiv_const] at der
   have eq:(0:TangentSpace PC x →L[ℝ] ℝ)=∑i,L i:=der
   have cancel:=evalSum L (X x) eq
   have alg(f g:↥N→ℝ)(v:(0:ℝ)=∑i,g i):(∑i,f i)=(∑i,(f i+g i)):=by rw [Finset.sum_add_distrib,←v,add_zero]
   exact alg (fun i=>p i x) (fun i=>L i (X x)) cancel
 have all:(∫x,V₀ x ∂μ)=0:=by
   calc
    _=∫x,∑i,h i x ∂μ:=integral_congr_ae (Eventually.of_forall sum)
    _=∑i,∫x,h i x ∂μ:=integral_finsetSum _ (fun i _=>(hc i).integrable_of_hasCompactSupport isClosed_closure.isCompact)
    _=0:=Finset.sum_eq_zero (fun i _=>integral i)
 have conv:Continuous V₀:=continuous_finsetSum _ (fun i _=>pc i)
 have nn(x:C):0≤V₀ x:=Finset.sum_nonneg (fun i _=>pn i x)
 letI:μ.IsOpenPosMeasure:=⟨fun O op non=>(c30rTod5_the_one_original_angular_measure_is_positive_on_every_true_open_room_of_its_actual_metric_atlas A μ read pos O op non).ne'⟩
 have ae:V₀=ᵐ[μ]0:=(integral_eq_zero_iff_of_nonneg nn (conv.integrable_of_hasCompactSupport isClosed_closure.isCompact)).mp all
 have at₀:V₀ x₀=0:=congrFun ((conv.ae_eq_iff_eq (μ:=μ) continuous_const).mp ae) x₀
 have pointPrice(j:↥N):p j x₀=w j x₀*E i₀ x₀:=by
   by_cases h:j.val=i₀
   · simp only [p,h]
   · have off:x₀∉tsupport (w j):=by
       intro hm
       have u:x₀∈V j.val:=sub j hm
       change x₀∈(if j.val=i₀ then (A.chart j.val).source else (A.chart j.val).source ∩ {x₀}ᶜ) at u
       rw [if_neg h] at u
       exact u.2 (mem_singleton x₀)
     simp only [p,image_eq_zero_of_notMem_tsupport off,zero_mul]
 change (∑i:↥N,p i x₀)=0 at at₀
 rw [Finset.sum_congr rfl (fun i _=>pointPrice i),←Finset.sum_mul,one,one_mul] at at₀
 exact at₀
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_nonnegative_written_charged_energy_of_the_same_physical_angular_current_vanishes_on_its_own_entire_chart_without_presuming_an_invariant_scalar_energy
