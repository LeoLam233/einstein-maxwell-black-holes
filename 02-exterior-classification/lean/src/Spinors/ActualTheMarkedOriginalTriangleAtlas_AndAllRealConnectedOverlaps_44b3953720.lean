import integration_tod3.SpinActualFullNativeBoundaryGenerationAndEdgeCorrectionFromThePhysicalCofaceListsOfTheMarkedCore

namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter Tod4 SpinClifford
open scoped Topology BigOperators ContDiff unitInterval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {X C J F E:Type*} [TopologicalSpace X] [TopologicalSpace C] [Fintype J] [LinearOrder J] [Fintype F] [DecidableEq F] [DecidableEq E]

theorem actual_spin_every_original_clipped_marked_star_is_preconnected_even_for_an_empty_overlap
    (r:ContinuousMap X C) (inc:ContinuousMap C X) (right:∀y,r (inc y)=y)
    (H:(ContinuousMap.id X).Homotopy (inc.comp r)) (fixed:∀t x,r (H (t,x))=r x)
    (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K) (t:Finset J) (ht:t.Nonempty) :
    IsPreconnected (r ⁻¹' actualSpinPhysicalOpenStar K e t) := by
  let V:=r ⁻¹' actualSpinPhysicalOpenStar K e t
  by_cases h:V.Nonempty
  · obtain ⟨_,c,_,_⟩:=actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior r inc right H fixed K e t ht h
    let _ : ContractibleSpace V:=c
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · change IsPreconnected V
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

theorem actual_spin_the_same_native_compact_simplex_account_identifies_every_physical_triple_without_any_extra_path_or_edge_read
    (r:ContinuousMap X C) (inc:ContinuousMap C X) (right:∀y,r (inc y)=y)
    (H:(ContinuousMap.id X).Homotopy (inc.comp r)) (fixed:∀t x,r (H (t,x))=r x)
    (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K) (A:ActualSpatialMetricAtlas X)
    (owner:J→X) (mark:∀j,(A.chart (owner j)).source=r ⁻¹' actualSpinPhysicalOpenStar K e {j})
    (tri:F→Fin 3→J) (ed:J→J→E) (fb:∀f,∃s∈K,Finset.univ.image (tri f)⊆s)
    (faces:∀a:ActualSpinPhysicalNerveTriangle K,∃f:F,tri f=actualSpinNerveFaceVertices a) :
    let c:=fun f=>inc (e.symm (actualSpinNativeBarycenterOnItsOriginalSimplex K (Finset.univ.image (tri f))
      (Finset.univ_nonempty.image _) (fb f)))
    let d₂:=actualSpinNativeTriangleBoundary tri ed
    (∀a,IsPreconnected (A.chart (owner a)).source) ∧
    (∀a b,IsPreconnected ((A.chart (owner a)).source∩(A.chart (owner b)).source)) ∧
      ∀i j k x,i<j→j<k→x∈(A.chart (owner i)).source→x∈(A.chart (owner j)).source→x∈(A.chart (owner k)).source→
      ∃(f:F) (V:Set X),owner ∘ tri f=![owner i,owner j,owner k] ∧ IsPreconnected V ∧ x∈V ∧ c f∈V ∧
        (∀y∈V,y∈(A.chart (owner i)).source∧y∈(A.chart (owner j)).source∧y∈(A.chart (owner k)).source) ∧
        d₂ (Pi.single f 1)=Pi.single (ed i j) 1+Pi.single (ed j k) 1+Pi.single (ed i k) 1 := by
  intro c d₂
  have con:=actual_spin_every_original_clipped_marked_star_is_preconnected_even_for_an_empty_overlap r inc right H fixed K e
  have read (a:J) (y:X):y∈(A.chart (owner a)).source ↔ 0<(e (r y)).val a:=by rw [mark];simp [actualSpinPhysicalOpenStar]
  refine ⟨fun a=>mark a ▸ con {a} (Finset.singleton_nonempty a),?_,?_⟩
  · intro a b
    have eq:(A.chart (owner a)).source∩(A.chart (owner b)).source=r ⁻¹' actualSpinPhysicalOpenStar K e {a,b}:=by
      ext y;change (y∈_ ∧ y∈_) ↔ ∀j∈({a,b}:Finset J),0<(e (r y)).val j
      simp only [read,Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
    rw [eq];exact con _ (Finset.insert_nonempty ..)
  · intro i j k x ij jk xi xj xk
    let t:Finset J:={i,j,k}
    let V:=r ⁻¹' actualSpinPhysicalOpenStar K e t
    have iff (y:X):y∈V ↔ 0<(e (r y)).val i ∧ 0<(e (r y)).val j ∧ 0<(e (r y)).val k:=by simp [V,t,actualSpinPhysicalOpenStar]
    have xm:x∈V:=(iff x).mpr ⟨(read i x).mp xi,(read j x).mp xj,(read k x).mp xk⟩
    obtain ⟨s,hs,hx⟩:=(e (r x)).property
    have sub:t⊆s:=by intro a ha;by_contra no;exact (xm a ha).ne' (hx.2.2 a no)
    let a:ActualSpinPhysicalNerveTriangle K:=⟨(i,j,k),ij,jk,s,hs,sub⟩
    obtain ⟨f,row⟩:=faces a
    have order:tri f=![i,j,k]:=row
    have triSet:Finset.univ.image (tri f)=t:=by
      rw [order]
      ext z
      simp [t,Finset.mem_image,Fin.exists_fin_succ,eq_comm]
    have n:t.Nonempty:=Finset.insert_nonempty ..
    have cm:c f∈V:=actual_spin_the_marked_barycenter_of_a_larger_physical_simplex_lies_in_every_original_face_star r inc right K e t (Finset.univ.image (tri f)) (triSet ▸ fun _ h=>h) _ _
    refine ⟨f,V,?_,con t n,xm,cm,?_,?_⟩
    · rw [order];funext l;fin_cases l <;> rfl
    · intro y hy
      exact ⟨(read _ _).mpr ((iff y).mp hy).1,(read _ _).mpr ((iff y).mp hy).2.1,(read _ _).mpr ((iff y).mp hy).2.2⟩
    · rw [actual_spin_single_native_triangle_has_its_three_specific_marked_edges]
      unfold actualSpinNativeTriangleEdgeRow
      rw [order];rfl

#print axioms actual_spin_every_original_clipped_marked_star_is_preconnected_even_for_an_empty_overlap
#print axioms actual_spin_the_same_native_compact_simplex_account_identifies_every_physical_triple_without_any_extra_path_or_edge_read
end
end EMClassification.Tod3.SpinObstruction