import C30RSeatEndsTheFourOriginalChartColumnsOfTheFinalMeasuredReciprocalGaugeKeepTheActualNullPairAndTheUnchangedPositiveScreenOfItsChosenMissingArmR2
import C30RSeatEndsAllTheTrueSignedGaussianSourcePointsIncludingTheOldHorizonReadTheSameOriginalEinsteinMaxwellEquationsInTheirPhysicalWrittenCoordinatesR2
import C30RSeatEndsTheSameTwoActualOrthogonalNullAxesAndTheirPositivePairingForceTheRealBalancedDiagonalConormalToBeStrictlyTimelikeAtTheActualOrVirtualAngularFootR5
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "PN" => ModelWithCorners.prod PC PC
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

theorem a_genuine_smooth_signed_physical_material_normal_room_reads_the_same_actual_two_fields_with_an_exact_half_null_pair_and_positive_screen_in_its_own_written_angle
 (H:ClassificationInput (M:=M) (S:=S))(Y:Ω×C→M)(i:C)
 (room:∀ᶠ z:Ω×C in 𝓝 (0,i),∃K:OpenPartialHomeomorph (Ω×C) M,
   z∈K.source ∧ Y=ᶠ[𝓝 z]K ∧ ContMDiffAt PN STModel ∞ Y z ∧ ContMDiffAt STModel PN ∞ K.symm (Y z))
 (k n:E)(A:Ω→L[ℝ]E)
 (jet:∀u v:Ω,(show E from mfderiv PN STModel Y (0,i) (u,v))=u.1 • k+u.2 • n+A v)
 (kk:H.g (Y (0,i)) k k=0)(nn:H.g (Y (0,i)) n n=0)(kn:H.g (Y (0,i)) k n=1/2)
 (orth:∀v:Ω,H.g (Y (0,i)) (A v) k=0 ∧ H.g (Y (0,i)) (A v) n=0):
 let e:=chartAt Ω i;let x:=nativeArmOriginalCenter i
 let χ:=fun z:E=>((z 0,z 1),e.symm (z 2,z 3))
 let X:=Y∘χ;let g:Cov2:=restMassActualNativeSpacetimeTensorPull X H.g;let f:Cov2:=restMassActualNativeSpacetimeTensorPull X H.F
 ∃O:Opens E,x∈O ∧ (∀z∈O,PhysicalRegularAt X z) ∧
 (∀a b,ContDiffOn ℝ ∞ (fun z=>g z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>f z a b) O) ∧
 (∀z∈O,(g z).det<0) ∧
 (∀u v:E,chartB g x u v=(u 0*v 1+u 1*v 0)/2+chartB g x (c30rTod5LiftArmScreen (u 2,u 3)) (c30rTod5LiftArmScreen (v 2,v 3))) ∧
 (∀v:Ω,v≠0→0<chartB g x (c30rTod5LiftArmScreen v) (c30rTod5LiftArmScreen v)) ∧ originalDiagonalInverseSquare g x<0:=by
 classical
 intro e x χ X g f
 let P:E→L[ℝ]Ω:=(axisRead 0).prod (axisRead 1)
 let Q:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 have qx:Q x=e i:=by ext <;>simp [x,nativeArmOriginalCenter,Q,e,axisRead,eAxis]
 have p0:P x=0:=by ext <;>simp [x,nativeArmOriginalCenter,P,e,axisRead,eAxis]
 have hx:i∈e.source:=mem_chart_source _ _
 have tx:Q x∈e.target:=qx.symm ▸ e.map_source hx
 have xc:χ x=(0,i):=by change (P x,e.symm (Q x))=_;rw [p0,qx,e.left_inv hx]
 have PS:ContMDiff NativeSpaceTimeModel PC ∞ P:=P.contDiff.contMDiff
 have QS:ContMDiff NativeSpaceTimeModel PC ∞ Q:=Q.contDiff.contMDiff
 have tang(z:E)(out:Q z∈e.target):
   let D:=mfderiv PC PC e.symm (Q z)
   ContMDiffAt NativeSpaceTimeModel PN ∞ χ z ∧ Injective D ∧
    mfderiv NativeSpaceTimeModel PN χ z=P.prod (D.comp Q):=by
  intro D
  have ds:ContMDiffAt PC PC ∞ e.symm (Q z):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds out)
  have df:ContMDiffAt PC PC ∞ e (e.symm (Q z)):=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds (e.map_target out))
  have lc:e∘e.symm=ᶠ[𝓝 (Q z)]id:=by
   filter_upwards [e.open_target.mem_nhds out] with w hw
   exact e.right_inv hw
  have pr:=lc.mfderiv_eq (I:=PC) (I':=PC)
  rw [mfderiv_comp _ (df.mdifferentiableAt (by simp)) (ds.mdifferentiableAt (by simp)),mfderiv_id] at pr
  have inj:Injective D:=by
   have back(w:Ω):mfderiv PC PC e (e.symm (Q z)) (D w)=w:=DFunLike.congr_fun pr w
   exact (show LeftInverse (mfderiv PC PC e (e.symm (Q z))) D from back).injective
  have ms:=ds.comp z (QS z)
  refine ⟨(PS z).prodMk ms,inj,?_⟩
  have v:=mfderiv_prodMk ((PS z).mdifferentiableAt (by simp)) (ms.mdifferentiableAt (by simp))
  have dP:mfderiv NativeSpaceTimeModel PC P z=P:=mfderiv_eq_fderiv.trans P.fderiv
  have dQ:mfderiv NativeSpaceTimeModel PC Q z=Q:=mfderiv_eq_fderiv.trans Q.fderiv
  have dS:mfderiv NativeSpaceTimeModel PC (e.symm∘Q) z=D.comp Q:=by rw [mfderiv_comp z (ds.mdifferentiableAt (by simp)) ((QS z).mdifferentiableAt (by simp)),dQ]
  exact v.trans (by rw [dP,dS])
 have tc:Tendsto χ (𝓝 x) (𝓝 (0,i)):=by simpa only [xc] using (tang x tx).1.continuousAt.tendsto
 have good:∀ᶠ z in 𝓝 x,PhysicalRegularAt X z:=by
  filter_upwards [tc.eventually room,(Q.continuous.tendsto x).eventually (e.open_target.mem_nhds tx)] with z hz out
  obtain ⟨K,hit,eq,ys,back⟩:=hz
  obtain ⟨smooth,inj,dχ⟩:=tang z out
  have ic:Injective (mfderiv NativeSpaceTimeModel PN χ z):=by
   rw [dχ]
   intro v w eq
   have pa:P v=P w:=congrArg Prod.fst eq
   have an:Q v=Q w:=inj (congrArg Prod.snd eq)
   apply PiLp.ext;intro j;fin_cases j
   · exact congrArg Prod.fst pa
   · exact congrArg Prod.snd pa
   · exact congrArg Prod.fst an
   · exact congrArg Prod.snd an
  have equal:K.symm∘Y=ᶠ[𝓝 (χ z)]id:=by
   filter_upwards [eq,K.open_source.mem_nhds hit] with u h hu
   exact (congrArg K.symm h).trans (K.left_inv hu)
  have dy:=equal.mfderiv_eq (I:=PN) (I':=PN)
  rw [mfderiv_comp _ (back.mdifferentiableAt (by simp)) (ys.mdifferentiableAt (by simp)),mfderiv_id] at dy
  have iy:Injective (mfderiv PN STModel Y (χ z)):=by
   apply LeftInverse.injective (g:=mfderiv STModel PN K.symm (Y (χ z)))
   intro u;exact DFunLike.congr_fun dy u
  refine ⟨ys.comp z smooth,?_⟩
  change Injective (mfderiv NativeSpaceTimeModel STModel (Y∘χ) z)
  rw [mfderiv_comp z (ys.mdifferentiableAt (by simp)) (smooth.mdifferentiableAt (by simp))]
  exact iy.comp ic
 obtain ⟨V,sub,vo,vx⟩:=_root_.mem_nhds_iff.mp good
 let O:Opens E:=⟨V,vo⟩
 obtain ⟨gs,fs,_,_,neg⟩:=every_actual_signed_four_dimensional_immersion_into_the_original_solution_reads_the_true_Einstein_Maxwell_equations_and_the_Lorentz_determinant_on_its_whole_open_source H X V vo sub
 let D:=mfderiv NativeSpaceTimeModel STModel X x
 let A':Ω→L[ℝ]E:=A.comp (mfderiv PC PC e.symm (Q x))
 let p:=Y (0,i)
 have ds:MDifferentiableAt PN STModel Y (χ x):=by
  rw [xc];obtain ⟨_,_,_,regular,_⟩:=room.self_of_nhds;exact regular.mdifferentiableAt (by simp)
 have read(u:E):D u=u 0 • k+u 1 • n+A' (Q u):=by
  have j:=mfderiv_comp_apply x ds ((tang x tx).1.mdifferentiableAt (by simp)) u
  change D u=(show E from mfderiv PN STModel Y (χ x) (mfderiv NativeSpaceTimeModel PN χ x u)) at j
  rw [(tang x tx).2.2] at j
  change D u=(show E from mfderiv PN STModel Y (χ x) (P u,mfderiv PC PC e.symm (Q x) (Q u))) at j
  rw [xc] at j
  exact j.trans (jet _ _)
 have zz (u:Ω):(c30rTod5LiftArmScreen u) 0=0 ∧ (c30rTod5LiftArmScreen u) 1=0 ∧ Q (c30rTod5LiftArmScreen u)=u:=by
  rcases u with ⟨a,b⟩;simp [Q,c30rTod5LiftArmScreen,axisRead,eAxis]
 have Lr(u:Ω):D (c30rTod5LiftArmScreen u)=A' u:=by rw [read,(zz u).1,(zz u).2.1,(zz u).2.2];simp
 let G:E→L[ℝ]E→L[ℝ]ℝ:=H.g p
 have sym(u v:E):G u v=G v u:=H.norm_original_g_is_symmetric_at_physical_tangents p u v
 have ori(u:Ω):G (A' u) k=0 ∧ G (A' u) n=0:=orth _
 have ort(u:Ω):G k (A' u)=0 ∧ G n (A' u)=0:=⟨(sym _ _).trans (ori u).1,(sym _ _).trans (ori u).2⟩
 have nk:G n k=1/2:=(sym n k).trans kn
 have real(u v:E):chartB g x u v=G (D u) (D v):=by
  have e:=actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g X x u v
  change _=H.g (Y (χ x)) (D u) (D v) at e
  change chartB (restMassActualNativeSpacetimeTensorPull X H.g) x u v=H.g (Y (0,i)) (D u) (D v)
  rw [xc] at e
  exact e
 have frame(u v:E):chartB g x u v=(u 0*v 1+u 1*v 0)/2+chartB g x (c30rTod5LiftArmScreen (u 2,u 3)) (c30rTod5LiftArmScreen (v 2,v 3)):=by
  rw [real,real,Lr,Lr,read u,read v]
  have gk:G k k=0:=kk
  have gn:G n n=0:=nn
  have gap:G k n=1/2:=kn
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,gk,gn,gap,nk,fun w=>(ori w).1,fun w=>(ori w).2,fun w=>(ort w).1,fun w=>(ort w).2]
  change _= (u 0*v 1+u 1*v 0)/2+G (A' (Q u)) (A' (Q v))
  ring
 have negdir:G (k-n) (k-n)<0:=by
  change H.g p (k-n) (k-n)<0
  have nkk:H.g p n k=1/2:=nk
  simp only [map_sub,_root_.sub_apply,kk,nn,kn,nkk,p]
  norm_num
 have positive(u:Ω)(un:u≠0):0<chartB g x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen u):=by
  rw [real,Lr]
  have nr:A' u≠0:=by
    intro h
    have d0:D (c30rTod5LiftArmScreen u)=D 0:=(Lr u).trans (h.trans D.map_zero.symm)
    have eq:c30rTod5LiftArmScreen u=0:=(sub vx).2 d0
    exact un ((zz u).2.2.symm.trans ((congrArg Q eq).trans Q.map_zero))
  have orth':G (A' u) (k-n)=0:=by rw [map_sub,(ori u).1,(ori u).2,sub_zero]
  exact actualTimelikeOrthogonalPositive H.g H.lorentz p (k-n) (A' u) negdir orth' nr
 have b (j:Ix4):g x 0 j=if j=1 then (1:ℝ)/2 else 0:=by
  rw [←chartB_axes g x 0 j,frame];fin_cases j <;>norm_num [eAxis,c30rTod5LiftArmScreen]
 have c (j:Ix4):g x 1 j=if j=0 then (1:ℝ)/2 else 0:=by
  rw [←chartB_axes g x 1 j,frame];fin_cases j <;>norm_num [eAxis,c30rTod5LiftArmScreen]
 exact ⟨O,vx,sub,fun j l=>⟨gs j l,fs j l⟩,fun z hz=>(neg z hz).1,frame,positive,
   (the_same_actual_two_null_axis_rows_make_the_genuine_balanced_diagonal_covector_strictly_timelike g x (1/2) (by norm_num) (neg x vx).1.ne b c).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_smooth_signed_physical_material_normal_room_reads_the_same_actual_two_fields_with_an_exact_half_null_pair_and_positive_screen_in_its_own_written_angle
