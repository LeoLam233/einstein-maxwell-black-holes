import integration_tod3.SpinActualPhysicalQuaternionDefectEvaluatesToZeroOnEveryNativeTetrahedron

/-! A barycentric nerve has cells only for strictly increasing triples.
The original physical prelift need not be normalized on loops or reverse
edges. The genuine double and single overlap defects, not assumed
symmetry of spin coordinates, correct all remaining ordered signs. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem actual_spin_normalized_two_cocycle_on_the_physical_nerve_vanishes_in_all_orders
    {J:Type*} [LinearOrder J] (c:J→J→J→ZMod 2)
    (coc:∀a b d e,c a b d+c a d e=c b d e+c a b e)
    (diag:∀a,c a a a=0) (back:∀a b,a < b→c a b a=0)
    (inc:∀a b d,a < b→b < d→c a b d=0) : ∀a b d,c a b d=0 := by
  have dbl₁ (a b:J) : c a a b=0:=by
    have h:=coc a a a b
    rwa [diag,zero_add,ActualDualWalk.zmod_two_add_self] at h
  have dbl₂ (a b:J) : c a b b=0:=by
    have h:=coc a b b b
    rw [ActualDualWalk.zmod_two_add_self,diag,zero_add] at h
    exact h.symm
  have turn (a b:J) : c a b a=0:=by
    rcases lt_trichotomy a b with h|rfl|h
    · exact back _ _ h
    · exact diag a
    · have h':=coc a b a b
      rwa [dbl₁,dbl₂,back b a h,add_zero,zero_add] at h'
  have sorted (a b d:J) (ab:a≤b) (bd:b≤d) : c a b d=0:=by
    rcases ab.eq_or_lt with rfl|a'
    · exact dbl₁ _ _
    rcases bd.eq_or_lt with rfl|b'
    · exact dbl₂ _ _
    exact inc _ _ _ a' b'
  have bottom (m a b:J) (ha:m≤a) (hb:m≤b) : c m a b=0:=by
    rcases le_total a b with h|h
    · exact sorted m a b ha h
    · have eqn:=coc m b a b
      rwa [sorted m b a hb h,turn,dbl₂,zero_add,zero_add] at eqn
  intro a b d
  let m:=min a (min b d)
  have ma:m≤a:=min_le_left .. 
  have mb:m≤b:=(min_le_right a _).trans (min_le_left ..)
  have md:m≤d:=(min_le_right a _).trans (min_le_right ..)
  have h:=coc m a b d
  rw [bottom m a b ma mb,bottom m b d mb md,bottom m a d ma md,zero_add,add_zero] at h
  exact h.symm

def actualSpinCorrectingSignsInAllOrders {J:Type*} [LinearOrder J]
    (s:J→J→ZMod 2) (single:J→ZMod 2) (back:J→J→ZMod 2) (a b:J) : ZMod 2 :=
  if a < b then s a b else if b < a then s b a+back b a+single b else single a

theorem actual_spin_original_face_primitive_and_physical_repeated_overlap_signs_correct_all_orders
    {M J:Type*} [TopologicalSpace M] [LinearOrder J]
    {A:ActualSpatialMetricAtlas M} (F:ActualC30RMarkedSpinPrelift A) (p:J→M)
    (s:J→J→ZMod 2) (single:J→ZMod 2) (back:J→J→ZMod 2)
    (one:∀a x,x∈(A.chart (p a)).source→F.defect (p a) (p a) (p a) x=single a)
    (two:∀a b x,a < b→x∈(A.chart (p a)).source→x∈(A.chart (p b)).source→
      F.defect (p a) (p b) (p a) x=back a b)
    (tri:∀a b d x,a < b→b < d→x∈(A.chart (p a)).source→x∈(A.chart (p b)).source→x∈(A.chart (p d)).source→
      F.defect (p a) (p b) (p d) x=s b d+s a b+s a d) :
    let t:=actualSpinCorrectingSignsInAllOrders s single back
    ∀a b d x,x∈(A.chart (p a)).source→x∈(A.chart (p b)).source→x∈(A.chart (p d)).source→
      F.defect (p a) (p b) (p d) x=t b d+t a b+t a d := by
  intro t a b d x ha hb hd
  let I:={j:J//x∈(A.chart (p j)).source}
  let D:=fun i j k:I=>F.defect (p i.val) (p j.val) (p k.val) x
  let B:=fun i j:I=>t i.val j.val
  let C:=fun i j k:I=>D i j k+(B j k+B i j+B i k)
  have loop (i:I) : B i i=single i.val:=by simp [B,t,actualSpinCorrectingSignsInAllOrders]
  have fwd (i j:I) (h:i < j) : B i j=s i.val j.val:=by
    simp only [B,t,actualSpinCorrectingSignsInAllOrders,ite_eq_left (show i.val < j.val from h)]
  have rev (i j:I) (h:i < j) : B j i=s i.val j.val+back i.val j.val+single i.val:=by
    simp only [B,t,actualSpinCorrectingSignsInAllOrders,ite_eq_right (not_lt.mpr (show i.val≤j.val from h.le)),
      ite_eq_left (show i.val < j.val from h)]
  have r:=actual_spin_normalized_two_cocycle_on_the_physical_nerve_vanishes_in_all_orders C
  have coc (i j k l:I) : C i j k+C i k l=C j k l+C i j l:=by
    have q:D i j k+D i k l=D j k l+D i j l:=F.defect_true_marked_cocycle i.property j.property k.property l.property
    change _+_+(_+_)=_+_+(_+_)
    let S:=B i j+B j k+B k l+B i l
    calc
      _=(D i j k+D i k l)+S+(B i k+B i k):=by dsimp [S];abel
      _=(D j k l+D i j l)+S+(B j l+B j l):=by rw [q,ActualDualWalk.zmod_two_add_self,ActualDualWalk.zmod_two_add_self]
      _=_:=by dsimp [S];abel
  have diag (i:I) : C i i i=0:=by
    change F.defect _ _ _ _+_=0
    rw [one i.val x i.property,loop]
    have e (z:ZMod 2) : z+(z+z+z)=0:=by rw [ActualDualWalk.zmod_two_add_self,zero_add,ActualDualWalk.zmod_two_add_self]
    exact e _
  have bk (i j:I) (h:i < j) : C i j i=0:=by
    change F.defect _ _ _ _+(B j i+B i j+B i i)=0
    rw [two i.val j.val x h i.property j.property,rev i j h,fwd i j h,loop]
    let z:=back i.val j.val+s i.val j.val+single i.val
    calc
      _=z+z:=by dsimp [z];abel
      _=0:=ActualDualWalk.zmod_two_add_self _
  have inc (i j k:I) (ij:i < j) (jk:j < k) : C i j k=0:=by
    change F.defect _ _ _ _+(B j k+B i j+B i k)=0
    rw [tri i.val j.val k.val x ij jk i.property j.property k.property,fwd j k jk,fwd i j ij,
      fwd i k (ij.trans jk),ActualDualWalk.zmod_two_add_self]
  have z:=r coc diag bk inc ⟨a,ha⟩ ⟨b,hb⟩ ⟨d,hd⟩
  let u:=t b d+t a b+t a d
  change F.defect (p a) (p b) (p d) x+u=0 at z
  calc
    _=F.defect (p a) (p b) (p d) x+(u+u):=by rw [ActualDualWalk.zmod_two_add_self,add_zero]
    _=u:=by rw [←add_assoc,z,zero_add]

#print axioms actual_spin_normalized_two_cocycle_on_the_physical_nerve_vanishes_in_all_orders
#print axioms actual_spin_original_face_primitive_and_physical_repeated_overlap_signs_correct_all_orders
end
end EMClassification.Tod3.SpinObstruction