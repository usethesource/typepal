package analysis.typepal;

import java.util.Collections;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicBoolean;

import io.usethesource.vallang.IValue;
import io.usethesource.vallang.IValueFactory;
import io.usethesource.vallang.impl.persistent.ValueFactory;

public class TModel {

    private static final IValueFactory VF = ValueFactory.getInstance();

    private Map<IValue, Set<IValue>> m = new HashMap<>();

    public void clear() {
        m.clear();
    }

    public IValue add(IValue v) {
        var added = new AtomicBoolean();
        m.compute(v, (_v, vs) -> {
            if (vs == null) {
                vs = Collections.newSetFromMap(new IdentityHashMap<>());
            }
            added.set(vs.add(v));
            return vs;
        });
        return VF.bool(added.get());
    }

    public IValue get(IValue v) {
        var list = VF.listWriter();
        var vs = m.get(v);
        if (vs != null) {
            vs.stream().forEach(list::append);
        }
        return list.done();
    }

    public IValue identityHashCode(IValue v) {
        return VF.integer(System.identityHashCode(v));
    }
}
 