import C30RSeatEndsTheOriginalDoubleNullNormalDifferenceAndItsThreeSpatialDirectionsGiveAnOpenLorentzInertiaConditionInTheSpaceOfAllFourMatricesR2
import C30RSeatEndsTheAngularlyBlendedAmbientMetricOfEachActualNondegenerateCornerHasASymmetricGenuineExtensionOnTheWholeSignedRoomAndKeepsEveryValueOnTheClosedPhysicalWedge
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency true
local notation "E" => SpaceTimeModel
local notation "Mtx" => Matrix Ix4 Ix4 ℝ
private theorem actualDirectionWeightIsInTheClosedUnitInterval (z:E):actualFaceNullAngularSwitch z∈Icc (0:ℝ) 1:=by
 let t:=actualFaceNullAngularRead z
 have p:=Real.smoothTransition.nonneg t
 have q:=Real.smoothTransition.le_one t
 have m:=Real.smoothTransition.nonneg (-t)
 have n:=Real.smoothTransition.le_one (-t)
 change 0≤(1+Real.smoothTransition t-Real.smoothTransition (-t))/2 ∧ (1+Real.smoothTransition t-Real.smoothTransition (-t))/2≤1
 constructor <;> linarith only [p,q,m,n]

/-- The extra interpolation parameter is compact; no continuity of the direction cutoff
at the vertex is assumed here. It is evaluated only after taking the common tube. -/
theorem the_whole_compact_family_of_genuine_signed_metrics_has_one_smaller_opposite_invariant_lorentzian_room_when_its_common_axis_block_has_the_original_physical_inertia
 (S:Set ℝ)(cs:IsCompact S)(g:ℝ→Cov2)(O:Opens E)
 (p:E)(po:p∈O)(zero:actualGraphNormalRadius p=0)
 (sm:∀s∈S,∀z∈O,∀i j,ContinuousAt (fun w:ℝ×E=>g w.1 w.2 i j) (s,z))
 (axis:∀s∈S,(g s p).transpose=g s p ∧ actualGraphFaceMetricPull (g s) p=g s p ∧ originalFiniteFaceLorentzInertia (g s p)):
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈S,∀z∈U,originalFiniteFaceLorentzInertia (originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s)) z):=by
 classical
 let J:=actualFaceReflectLinear
 have jp:J p=p:=actualFaceReflectLinear_fixes_axis p zero
 let K:Set (ℝ×ℝ):=S×ˢIcc (0:ℝ) 1
 have kc:IsCompact K:=cs.prod isCompact_Icc
 let front:(ℝ×ℝ)×E→ℝ×E:=fun w=>(w.1.1,w.2)
 let back:(ℝ×ℝ)×E→ℝ×E:=fun w=>(w.1.1,J w.2)
 have fc:Continuous front:=(continuous_fst.comp continuous_fst).prodMk continuous_snd
 have bc:Continuous back:=(continuous_fst.comp continuous_fst).prodMk (J.continuous.comp continuous_snd)
 let c:Ix4→Ix4→ℝ:=fun i j=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j
 let raw:((ℝ×ℝ)×E)→Mtx:=fun w i j=>
   c i j*g w.1.1 (J w.2) i j+w.1.2*(g w.1.1 w.2 i j-c i j*g w.1.1 (J w.2) i j)
 let f:((ℝ×ℝ)×E)→Mtx:=fun w i j=>(raw w i j+raw w j i)/2
 have cc(k:ℝ×ℝ)(hk:k∈K):ContinuousAt f (k,p):=by
   have ib:J p∈O:=jp.symm ▸ po
   have rc(i j:Ix4):ContinuousAt (fun w=>raw w i j) (k,p):=by
     let F:ℝ×E→ℝ:=fun z=>g z.1 z.2 i j
     have a:ContinuousAt F (front (k,p)):=sm k.1 hk.1 p po i j
     have b:ContinuousAt F (back (k,p)):=sm k.1 hk.1 (J p) ib i j
     have af:ContinuousAt (F∘front) (k,p):=a.comp fc.continuousAt
     have ab:ContinuousAt (F∘back) (k,p):=b.comp bc.continuousAt
     have nb:ContinuousAt (fun w=>c i j*(F∘back) w) (k,p):=continuousAt_const.mul ab
     have lc:ContinuousAt (fun w:((ℝ×ℝ)×E)=>w.1.2) (k,p):=(continuous_snd.comp continuous_fst).continuousAt
     exact nb.add (lc.mul (af.sub nb))
   exact continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>((rc i j).add (rc j i)).div_const 2))
 have eq(k:ℝ×ℝ)(hk:k∈K):f (k,p)=g k.1 p:=by
   have a:=axis k.1 hk.1
   have raw0(i j:Ix4):raw (k,p) i j=g k.1 p i j:=by
     have am:=congrArg (fun Z:Mtx=>Z i j) a.2.1
     change c i j*g k.1 (actualGraphSpacetimeFaceReflect p) i j=g k.1 p i j at am
     rw [←actualFaceReflectLinear_reads_same] at am
     change c i j*g k.1 (J p) i j+k.2*(g k.1 p i j-c i j*g k.1 (J p) i j)=_
     rw [am];ring
   ext i j
   have sy:=congrArg (fun Z:Mtx=>Z i j) a.1
   change g k.1 p j i=g k.1 p i j at sy
   change (raw (k,p) i j+raw (k,p) j i)/2=_
   rw [raw0,raw0,sy];ring
 let good:= {A:Mtx|originalFiniteFaceLorentzInertia A}
 have og:IsOpen good:=the_genuine_four_matrix_inertia_measured_by_its_own_fixed_negative_line_and_whole_complementary_positive_three_plane_is_an_open_physical_condition
 let D:=interior (f ⁻¹'good)
 have kk:K×ˢ({p}:Set E)⊆D:=by
   rintro ⟨k,z⟩ ⟨hk,hz⟩
   have hz':z=p:=hz
   subst z
   have fk:f (k,p)∈good:=by rw [eq k hk];exact (axis k.1 hk.1).2.2
   exact mem_interior_iff_mem_nhds.mpr ((cc k hk).preimage_mem_nhds (og.mem_nhds fk))
 obtain ⟨V,Z,_,zo,kv,pz,box⟩:=generalized_tube_lemma kc isCompact_singleton isOpen_interior kk
 let T:Opens E:=⟨Z∩O,zo.inter O.isOpen⟩
 let U:=T⊓(⟨J ⁻¹' T,T.isOpen.preimage J.continuous⟩:Opens E)
 have tp:p∈T:=⟨pz (mem_singleton p),po⟩
 have fix:MapsTo J U U:=by
   intro z h;refine ⟨h.2,?_⟩
   change J (J z)∈T
   rw [actualFaceReflectLinear_involutive];exact h.1
 have jt:J p∈T:=by rw [jp];exact tp
 have up:p∈U:=⟨tp,jt⟩
 refine ⟨U,up,fun _ hz=>hz.1.2,fix,?_⟩
 intro s ss z hz
 let l:=actualFaceNullAngularSwitch z
 have k:(s,l)∈K:=⟨ss,actualDirectionWeightIsInTheClosedUnitInterval z⟩
 have hit:((s,l),z)∈D:=box ⟨kv k,hz.1.1⟩
 have goodF:f ((s,l),z)∈good:=(show D⊆f ⁻¹'good from interior_subset) hit
 have val:f ((s,l),z)=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s)) z:=by
   ext i j
   change (raw ((s,l),z) i j+raw ((s,l),z) j i)/2=_
   have r(i j:Ix4):raw ((s,l),z) i j=actualFaceNullBlendedMetric (g s) z i j:=by
     dsimp only [raw,c,l,J]
     rw [actualFaceReflectLinear_reads_same]
     rfl
   rw [r,r];rfl
 rw [←val]
 exact goodF

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_compact_family_of_genuine_signed_metrics_has_one_smaller_opposite_invariant_lorentzian_room_when_its_common_axis_block_has_the_original_physical_inertia
